import hmac
from typing import *
from Bevl import Bevl_Node
from Graph import Graph, Node
import heapq
import hashlib
import json
import math
from web3 import Web3
import time
import random
from pygm import SortedList
from MpDag import MpDag, MpDag_Node
from SMT import SMT_Node, SMT



def backward_expanded(G:Graph, w:str)->List[Tuple[int, float]]:
    '''
    给定关键字w，对其进行后向扩展
    使用多源dijkstra算法，按照扩展距离的先后获得被扩展的顶点
    input:
    
    output:
        expanded_vertices - 后向扩展中被访问的顶点以及扩展距离，按扩展距离排序。元素为一个tuple: (vid, dist)
    '''

    # 找到所有包含w的结点
    S : Set[str] = G.keywords[w]
    

    # 创建超级源节点 s*
    super_source:str = "__super_source__"

    # 带有虚拟路径的邻接表
    dict1 = {super_source: {v:.0 for v in S}}
    adj:Dict[str, Dict[str, float]] = {**dict1, **G.adj}
    
    dist = {super_source:0}
    ord:int = 0
    pre = {}
    visited = set()         # 被访问过的顶点
    Q = [(0, super_source)]

    # 后向扩展中被访问的顶点以及扩展距离，按扩展距离排序。元素为一个tuple，(vid, dist)
    expanded_vertices:List[Tuple[int, float]] = []      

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
                    # pre[v] = u
                    heapq.heappush(Q, (dist[v], v))

        # 更新expanded_vertices
        if ord > 0:
            expanded_vertices.append((u, d))
        ord += 1

    return expanded_vertices






def construct_index(G:Graph, w:str, epsilon:int, m:int) -> Tuple[SortedList, List[Bevl_Node], SMT, MpDag]:
    '''
    给定关键字w，构造对应的索引

    input:
        epsilon - PGM-index的参数（误差界）
        m - SMT的fanout
    output:
        pgm_index
        bevl - BEVL 列表
        T - SMT
        mpdag - MP-DAG索引
    '''

    # 构造MP-DAG索引，并获取后向扩展的顶点
    # expanded_vertices = backward_expanded(G, w)
    expanded_vertices = []
    mpdag_index = MpDag(G, w, expanded_vertices)

    # 构造本文的索引
    # 将顶点增序排列，然后写入BEVL
    bevl:List[Bevl_Node] = []
    for u,d in expanded_vertices:
        nd = Bevl_Node(u)
        bevl.append(nd)
    bevl.sort(key=lambda x: x.key)

    # 构造PGM-index：具体地，使用SortedList容器，对所有被扩展的顶点排序，并在其上构造多层模型
    pgm_index = SortedList([x.key for x in bevl], epsilon=epsilon)

    # 填充BEVL中每个元素的digest字段
    for i in range(len(bevl)-1, -1, -1):
        if i== len(bevl)-1:
            bevl[i].ptr = bytes(32)
        else:
            bevl[i].ptr = bevl[i+1].digest()
    

    # 在BEVL上构造m-叉SMT。
    T = SMT(bevl, m)

    return pgm_index, bevl, T, mpdag_index



        
def construct(G:Graph, web3:Web3, contract, epsilon:int, m:int, W_set = None)->   \
        Tuple[Dict[str, SortedList], Dict[str, List[Bevl_Node]], Dict[str, SMT], Dict[str, MpDag], int]:
    '''
    DO生成图对应的ADS，并将AC_w发送至智能合约。
    若W_set为空，对图中所有关键字构造索引；否则，只对W_set中指定的关键字构造索引


    input:
        epsilon - PGM-Index的误差界参数，默认为64
        m - m路SMT
        W_set - 要生成索引的目标关键字。若为None，则表明对图数据库中所有关键字都构造索引
    output:
        PGM_INDEX - w->pgm index
        BEVL - w-> bevl
        Tree - w->smt
        MPDAG_INDEX - w->mpdag index
        gas - gas used
    '''

    # 储存多个关键字的BEVL
    BEVL:Dict[str, List[Bevl_Node]] = {}
    # 储存多个关键字的PGM-Index
    PGM_INDEX:Dict[str, SortedList] = {}
    # 储存多个关键字的SMT
    Tree:Dict[str, SMT] = {}
    # 储存每个关键字对应SMT的根哈希
    Root_Digest:Dict[str, bytes] = {}
    # 储存每个关键字对应的MP-DAG索引
    MPDAG_INDEX:Dict[str, MpDag] = {}

    # 需要处理每个w
    if W_set is None:
        W_set = G.keywords
    
    # start = time.perf_counter()  # 开始计时

    for w in W_set:
        # 构造索引
        pgm_index_w, bevl_w, T_w, mpdag_w = construct_index(G, w, epsilon, m)
        PGM_INDEX[w] = pgm_index_w
        BEVL[w] = bevl_w
        Tree[w] = T_w
        Root_Digest[w] = T_w.tree_array[-1].dig
        MPDAG_INDEX[w] = mpdag_w
    
    # end = time.perf_counter()  # 结束计时
    # print(f"索引构造耗时: {end - start:.4f} 秒")  # 保留4位小数

    # 将Ac_w发送至智能合约
    batch_size = 1000
    gas = batch_add(Root_Digest, batch_size, web3, contract)    # 消耗的gas

    return PGM_INDEX, BEVL, Tree, MPDAG_INDEX, gas






def batch_add(Root_Digest:Dict[str,bytes], batch_size:int, web3, contract):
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
    total_size=len(Root_Digest)

    # 计算要分多少个batch
    math.ceil(total_size/batch_size)

    # 将数据按照batch_size分组
    # 剩余未被处理的k-v pair数
    remain_size=total_size
    # 消耗的gas
    gas=0

    # ACC中的键与值
    keys = list(Root_Digest.keys())
    values = [Root_Digest[k] for k in keys]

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
        _v_list=[Web3.toBytes(v) for v in v_list]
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





def construct_for_test(G:Graph, web3:Web3, contract, epsilon:int, m:int, W_set = None)->   \
        Tuple[Dict[str, SortedList], Dict[str, List[Bevl_Node]], Dict[str, SMT], Dict[str, MpDag], int]:
    '''
    DO生成图对应的ADS，并将AC_w发送至智能合约。
    若W_set为空，对图中所有关键字构造索引；否则，只对W_set中指定的关键字构造索引


    input:
        epsilon - PGM-Index的误差界参数，默认为64
        m - m路SMT
        W_set - 要生成索引的目标关键字。若为None，则表明对图数据库中所有关键字都构造索引
    output:
        total_bytes - 索引存储开销（字节为单位）
    '''

    # 储存多个关键字的BEVL
    BEVL:Dict[str, List[Bevl_Node]] = {}
    # 储存多个关键字的PGM-Index
    PGM_INDEX:Dict[str, SortedList] = {}
    # 储存多个关键字的SMT
    Tree:Dict[str, SMT] = {}
    # 储存每个关键字对应SMT的根哈希
    Root_Digest:Dict[str, bytes] = {}
    # 储存每个关键字对应的MP-DAG索引
    MPDAG_INDEX:Dict[str, MpDag] = {}

    # 需要处理每个w
    if W_set is None:
        W_set = G.keywords
    
    # start = time.perf_counter()  # 开始计时
    total_bytes = 0

    for w in W_set:
        # 构造索引
        pgm_index_w, bevl_w, T_w, mpdag_w = construct_index(G, w, epsilon, m)
        # PGM_INDEX[w] = pgm_index_w
        # BEVL[w] = bevl_w
        # Tree[w] = T_w
        # Root_Digest[w] = T_w.tree_array[-1].dig
        # MPDAG_INDEX[w] = mpdag_w

        # 计算w对应索引的存储开销：包含bevl, SMT, MP-DAG三部分        
        # bevl：
        total_bytes = total_bytes + len(bevl_w) * 20
        # SMT
        for nd in T_w.tree_array:
            total_bytes += nd.__size__()
        # MP-DAG
        for _, mpdag_node_list in mpdag_w.forest.items():
            for nd in mpdag_node_list:
                total_bytes += nd.size()
        
    
    # end = time.perf_counter()  # 结束计时
    # print(f"索引构造耗时: {end - start:.4f} 秒")  # 保留4位小数

    # 将Ac_w发送至智能合约
    # batch_size = 1000
    # gas = batch_add(Root_Digest, batch_size, web3, contract)    # 消耗的gas

    return total_bytes