import hmac
from typing import Dict, Optional, Set, Tuple, Any, List
from Graph import Graph, Node
import heapq
import hashlib
import json
import math
from web3 import Web3
import time
import random
from MpDag import mpdag_node
from collections import OrderedDict




def construct_MpDag(G:Graph, w:str)-> Tuple[Dict[str, List[mpdag_node]], bytes]:
    '''
    给定关键字w，构造对应的MP-DAG索引。本质上，是构造带有merkle结构的后向扩展树
    使用列表维护树结构，在后向扩展的过程中构造树
    '''

    # 树结构。key为子树根结点对应图顶点的id，value为一个列表用于存储子树。多棵子树构成一个森林
    forest:Dict[str, List[mpdag_node]] = OrderedDict()


    # 找到所有包含w的结点
    S : Set[str] = G.keywords[w]

    # 创建超级源节点 s*
    super_source:str = "__super_source__"

    # 带有虚拟边的邻接表
    dict1 = {super_source: {v:.0 for v in S}}
    adj:Dict[str, Dict[str, float]] = {**dict1, **G.adj}
    
    dist = {super_source:0}
    ord:int = 0
    pre = {}
    visited = set()
    Q = [(0, super_source)]

    locaton:Dict[str, Tuple[str, int]] = {}  # 辅助结构，在后向扩展中，记录每个顶点在forset中的位置(root, i)

    # Dijkstra求各个后向拓展树
    while Q:
        d, u = heapq.heappop(Q)
        if u in visited:
            continue
        visited.add(u)

        # 松弛边
        if u in adj:
            for v,w in adj[u].items():
                if v not in dist:
                    dist[v] = float('inf')
                if dist[v] > dist[u] + w:
                    dist[v] = dist[u] + w
                    pre[v] = u
                    heapq.heappush(Q, (dist[v], v))

        if ord > 0:
            # 判断是否为子树的根结点
            if d == .0:
                # 构造树结点作为root
                tree_node = mpdag_node(G.nodes[u], d)
                forest[u] = [tree_node]
                locaton[u] = (u, 0)         # 更新辅助结构location

            # 对于非根结点，不仅需要构造结点，还需要更新父结点中的children数组
            else:
                tree_node = mpdag_node(G.nodes[u], d)
                root_id, i = locaton[pre[u]]
                forest[root_id].append(tree_node)
                forest[root_id][i].children.append(len(forest[root_id])-1)
                locaton[u] = (root_id, len(forest[root_id])-1)         # 更新辅助结构location           

        ord += 1
    
    # 遍历所有树，填充每个结点的pos字段
    sorted_list = []        # 用于辅助获取每个id在有序序列中的索引
    for _, list_mpdag_node in forest.items():
        for nd in list_mpdag_node:
            sorted_list.append(nd.graph_node.id)
    sorted_list = sorted(sorted_list)       # 排序
    idx_id = {}         # 储存每个id在有序序列中的索引
    for i in range(0, len(sorted_list)):
        idx_id[sorted_list[i]] = i
    
    for _, list_mpdag_node in forest.items():
        # 填充pos字段
        for i in range(0, len(list_mpdag_node)):
            list_mpdag_node[i].pos = idx_id[int(list_mpdag_node[i].graph_node.id)]


    # 递归地计算树的根哈希
    root_digest:List[bytes] = []        # 各棵树的根哈希
    for root_id, list_mpdag_node in forest.items():
        root_digest.append(compute_merkle(list_mpdag_node, 0))
    # 将所有根哈希级联求哈希作为对应于此关键字w的digest
    msg = b''.join(root_digest)
    m = hashlib.sha256()
    m.update(msg)

    return forest, m.digest()




def compute_merkle(tree:List[mpdag_node], current_idx:int)->bytes:
    '''
    为MP-DAG中加入merkle结构（计算每个结点中的digest）
    递归进行。对每个MP-DAG结点，先获取子结点的digest，然后计算求解本身的digest并返回
    input:
        tree - 一棵树，以数组形式存储
        current_idx - 当前结点在tree数组中的索引
    
    output:
        此结点的digest
    '''

    # 递归边界：对于叶结点，计算digest并返回
    if tree[current_idx].children is None:
        tree[current_idx].digest = tree[current_idx].get_digest([])
        return tree[current_idx].digest
    
    # 非叶结点
    children_digest = []        # 子结点的digest
    for child in tree[current_idx].children:
        children_digest.append(compute_merkle(tree, child))
    tree[current_idx].digest = tree[current_idx].get_digest(children_digest)
    return tree[current_idx].digest





def get_path(pre:Dict[str, str], u:str, super_source:str) -> Tuple[str]:
    '''
    回溯路径，注意，返回的是一个元组而非列表
    '''
    pt = []
    cur = u
    while cur != super_source:
        pt.append(cur)
        cur = pre[cur]
    return tuple(pt)






def construct(G:Graph, web3:Web3, contract, W_set = None)->   \
        Tuple[Dict[str, Dict[str, List[mpdag_node]]], int]:
    '''
    DO生成图对应的ADS，并将AC_w发送至智能合约。
    若W_set为空，对图中所有关键字构造索引；否则，只对W_set中指定的关键字构造索引

    output:
        index - 各个关键字对应的MP-DAG索引
        gas - 链上储存digest花费的gas
    '''


    # 处理每个w
    if W_set is None:
        W_set = G.keywords
    
    # 各个w的digest
    digests = {}
    # 各个w的索引
    index = {}

    # start = time.perf_counter()  # 开始计时

    for w in W_set:
        # 索引与digest
        forest, digest_w = construct_MpDag(G, w)
        digests[w] = digest_w
        index[w] = forest
    
    # end = time.perf_counter()  # 结束计时
    # print(f"索引构造耗时: {end - start:.4f} 秒")  # 保留4位小数

    # 将Ac_w发送至智能合约
    batch_size = 1000
    gas = batch_add(digests, batch_size, web3, contract)    # 消耗的gas

    return index, gas    



def construct_for_test(G:Graph, web3:Web3, contract, W_set = None)->   \
        Tuple[Dict[str, Dict[str, List[mpdag_node]]], int]:
    '''
    DO Construct的测试版本
    为了节约内存，选择不将MP-DAG存储入index。即，MP-DAG是临时的

    output:
        total_bytes - 索引的存储开销
    '''


    # 处理每个w
    if W_set is None:
        W_set = G.keywords
    
    # 各个w的digest
    digests = {}
    # 各个w的索引
    index = {}

    total_bytes = 0     # 索引的总字节数

    # start = time.perf_counter()  # 开始计时

    for w in W_set:
        # 索引与digest
        forest, digest_w = construct_MpDag(G, w)
        digests[w] = digest_w
        # index[w] = forest

        # 计算索引存储开销
        for _, mpdag_node_list in forest.items():
            for nd in mpdag_node_list:
                total_bytes += nd.size()
        
    
    # end = time.perf_counter()  # 结束计时
    # print(f"索引构造耗时: {end - start:.4f} 秒")  # 保留4位小数

    # 将Ac_w发送至智能合约
    batch_size = 1000
    gas = 0
    # gas = batch_add(digests, batch_size, web3, contract)    # 消耗的gas

    return total_bytes, gas






def batch_add(acc:Dict[str,int], batch_size:int, web3, contract):
    '''
    setup阶段，调用智能合约，将生成的ADS字典分批加入区块链。可能存在一部分元素不足batch_size，最后当作一个batch处理。
    input:
        acc -  setup阶段生成的字典，key为w，value为对应的Acc
        batch_size - 每个batch的大小
        web3 - Web3对象
        contract - 合约对象
    output:
        gas - 花费的gas
    '''
    # 计算ADS的size
    total_size=len(acc)

    # 计算要分多少个batch
    math.ceil(total_size/batch_size)

    # 将数据按照batch_size分组
    # 剩余未被处理的k-v pair数
    remain_size=total_size
    # 消耗的gas
    gas=0

    # ACC中的键与值
    keys = list(acc.keys())
    values = [acc[k] for k in keys]

    while remain_size>0:
        # 当前批次的大小
        current_size=0
        if remain_size>=batch_size:
            current_size=batch_size
        else:
            current_size=remain_size
        
        # 取出current_size个k-v pair
        k_list = keys[0:current_size]
        del keys[0:current_size]
        v_list= values[0:current_size]
        del values[0:current_size]
        
        # 调用智能合约，将两个list发送至合约，从而设置合约中的mapping
        # 首先将两个list中的元素转换为ABI要求的数据类型
        _k_list=[Web3.toText(text=k) for k in k_list]
        _v_list=[v for v in v_list]
        # 调用合约，并await，得到gas消耗
        # 通过type参数指定存入合约的哪个mapping
        tx_hash=contract.functions.batch_setADS(_k_list, _v_list, current_size).transact({
            'from':web3.eth.accounts[0], 
            'gasPrice': web3.eth.gasPrice, 
            'gas': 9007199290})
        
        tx_receipt = web3.eth.get_transaction_receipt(tx_hash)
        gas += tx_receipt['gasUsed']

        # 更新剩余数量
        remain_size=remain_size-current_size

    return gas






# 调试
if __name__ == "__main__":
    G = Graph()
    # 结点
    n1 = Node("1", {"a", "b"})
    G.add_node(n1)
    n2 = Node("2", {"c", "d"})
    G.add_node(n2)
    n3 = Node("3", {"b"})
    G.add_node(n3)
    n4 = Node("4", {"a", "e"})
    G.add_node(n4)
    
    # 边
    G.add_edge("1", "2", 7)
    G.add_edge("2", "3", 1)
    G.add_edge("4", "2", 4)

    # 测试MP-DAG构造
    mp_dag, _ = construct_MpDag(G, "b")
    for k, l in mp_dag.items():
        print(k)
        for nd in l:
            print(nd)