from cmath import inf
import hmac
from sys import flags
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
import numpy as np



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






def construct_index(G:Graph, w:str, epsilon:int, m:int, interval_bounds:List[float]) -> Tuple[SortedList, List[Bevl_Node], SMT, MpDag]:
    '''
    给定关键字w，构造对应的索引。为了描述统一，我们规定tier等价于距离区间号。
    对应的interval_bounds也在此函数中生成，使用指数桶算法

    input:
        epsilon - PGM-index的参数（误差界）
        m - SMT的fanout
        interval_bounds - 元数据，储存距离区间的bound。例如，bounds列表[0, 5, 10]代表距离区间 [0,5), [5,10), [10, +inf)
                            在经过算法处理后，interval_bounds的每一位不仅存距离区间的bound，还存储属于这一tier的bevl列表元素范围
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

    # 生成指数增长的距离区间
    assign_interval(expanded_vertices[-1][1], interval_bounds)
    # print(f"interval bounds:{interval_bounds}")

    # 构造本文的索引
    # 首先将顶点分到不同的距离区间；每个区间内的点根据id增序排列，然后写入BEVL
    bevl:List[Bevl_Node] = []
    j = 0       # expanded_vertices的游标，记录最新访问的位置

    for i in range(len(interval_bounds)):
        interval_lb = interval_bounds[i]        # 此范围区间的下界
        interval_ub = interval_bounds[i+1] if i < len(interval_bounds)-1 else inf       # 此范围区间的上界
        tier_lb = j         # 此tier在bevl列表中的下界
        tier_ub = j         # 此tier在bevl列表中的上界

        # 向后扫描expanded_vertices，获取属于此区间的所有顶点，将其排序后写入bevl
        v_tier:List[Bevl_Node] = []         # 缓存此区间的顶点
        while j<len(expanded_vertices) and expanded_vertices[j][1] >= interval_lb and expanded_vertices[j][1] < interval_ub:
            v_tier.append(Bevl_Node((i, expanded_vertices[j][0]), expanded_vertices[j][1]))
            j += 1
        
        # 将v_tier中的结点按照id排序后，写入bevl末尾
        if len(v_tier) > 0:
            v_tier.sort(key=lambda x: x.key[1])
            bevl.extend(v_tier)
        
        # 补充完善interval_bounds
        if tier_lb == j:        # 不存在结点属于此距离区间
            interval_bounds[i] = (interval_bounds[i], None, None)
        else:
            interval_bounds[i] = (interval_bounds[i], tier_lb, j-1)
    

    # 构造PGM-index：具体地，使用SortedList容器，对所有被扩展的顶点排序，并在其上构造多层模型
    # 输入模型的键为复合键，需要将其转换为一个正整数。因此，定义转换 x = tier*(2^32) + id，等价于将tier向左移位32bit
    pgm_index = SortedList([x.key[0]*4294967296 + x.key[1] for x in bevl], epsilon=epsilon)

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
    Tuple[Dict[str, SortedList], Dict[str, List[Bevl_Node]], Dict[str, SMT], Dict[str, MpDag], Dict[str, List[Tuple[float,int,int]]], int]:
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
        INTERVAL_BOUNDS - w->interval bounds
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
    # 储存每个关键字对应的interval_bounds
    INTERVAL_BOUNDS:Dict[str,List[float]] = {}

    # 需要处理每个w
    if W_set is None:
        W_set = G.keywords
    
    # start = time.perf_counter()  # 开始计时

    for w in W_set:
        # 生成对应于w的interval_bounds
        interval_bounds_w:List[float] = []
        # 构造索引
        pgm_index_w, bevl_w, T_w, mpdag_w = construct_index(G, w, epsilon, m, interval_bounds_w)
        PGM_INDEX[w] = pgm_index_w
        BEVL[w] = bevl_w
        Tree[w] = T_w
        Root_Digest[w] = T_w.tree_array[-1].dig
        MPDAG_INDEX[w] = mpdag_w
        INTERVAL_BOUNDS[w] = interval_bounds_w
    
    # end = time.perf_counter()  # 结束计时
    # print(f"索引构造耗时: {end - start:.4f} 秒")  # 保留4位小数

    # 将Ac_w发送至智能合约
    batch_size = 1000
    gas = batch_add(Root_Digest, batch_size, web3, contract)    # 消耗的gas

    return PGM_INDEX, BEVL, Tree, MPDAG_INDEX, INTERVAL_BOUNDS, gas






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





def assign_interval(max_d:float, interval_bounds:List[float], alpha:int = 2):
    '''
    给定对应于w的后向扩展距离分布，生成适当的interval bounds。
    使用指数桶生成指数增长区间
    input:
        max_d - 后向扩展的最大距离
        interval_bounds - 空的距离区间
        alpha - 指数参数。默认为2
    '''
    buckets = []
    cur = 0
    while cur <= max_d:
        next_cur = max(cur + 1, int(np.ceil(cur * alpha)) if cur > 0 else 1)
        # buckets.append((cur, next_cur))
        interval_bounds.append(cur)
        cur = next_cur


if __name__ == "__main__":
    x = []
    assign_interval(8, x)
    print(x)






def construct_for_test(G:Graph, web3:Web3, contract, epsilon:int, m:int, W_set = None):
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
        INTERVAL_BOUNDS - w->interval bounds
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
    # 储存每个关键字对应的interval_bounds
    INTERVAL_BOUNDS:Dict[str,List[float]] = {}

    # 需要处理每个w
    if W_set is None:
        W_set = G.keywords
    
    # start = time.perf_counter()  # 开始计时
    total_bytes = 0

    for w in W_set:
        # 生成对应于w的interval_bounds
        interval_bounds_w:List[float] = []
        # 构造索引
        pgm_index_w, bevl_w, T_w, mpdag_w = construct_index(G, w, epsilon, m, interval_bounds_w)
        
        # 计算w对应索引的存储开销：包含bevl, SMT, MP-DAG三部分        
        # bevl：
        total_bytes = total_bytes + len(bevl_w) * 28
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
