from MpDag import MpDag
import server
from Bevl import Bevl_Node
from Graph import Graph, Node
import hashlib
from pygm import SortedList
from SMT import SMT_Node, SMT
from typing import *
import math
from web3 import Web3




def verify_old(W_q:List[str], tau:float, w_b:str, VO, R, MPDAG_INDEX:Dict[str, MpDag], INTERVAL_BOUNDS:Dict[str, List[Tuple[float,int,int]]], web3:Web3, contract):
    '''
    用户对返回的结果进行验证

    output:
        Roots
        result_subtree - 每个matched root对应的result subtree
    '''

    # 从区块链中取回W_q中各关键字对应的SMT根哈希
    dig_list = contract.functions.batch_get_ADS(W_q, len(W_q)).call()
    dig_dict = {W_q[i]:dig_list[i] for i in range(len(W_q))}

    Roots = []

    # 验证Bevl_b的头结点
    bevl_b:List[Bevl_Node] = VO[0][0]
    pi_ht = VO[0][1]
    SMT.verMem(pi_ht, dig_dict[w_b], bevl_b[0].key[1])
    for i in range(len(pi_ht)-1):       # 根据merkle path，保证确实是头节点
        assert pi_ht[i].on_path_pos == 0
    

    # 遍历bevl_b，验证每个pi_r
    for r in range(len(bevl_b)):
        if r > 0:
            if bevl_b[r] != "fake":
                assert bevl_b[r].digest() == bevl_b[r-1].ptr
        if r == len(bevl_b) - 1:
            if bevl_b[r] == "fake":
                assert bevl_b[r-1].ptr == bytes(32)
            else:
                assert server.find_tier(INTERVAL_BOUNDS[w_b], tau) < bevl_b[r].key[0]
            continue

        u = bevl_b[r].key[1]
        d_b = bevl_b[r].dist

        if d_b > tau:
            continue
        
        pi_r = VO[r+1]      # 从VO中取出pi_r

        if pi_r[0] == 0:
            w_i, wit_list = pi_r[1]
            t_i = server.find_tier(INTERVAL_BOUNDS[w_i], tau-d_b)
            # 验证0..t_i所有层都不包含u
            for j in range(0, t_i+1):
                SMT.verNonmem(wit_list[j], dig_dict[w_i], (j, u))
        else:
            s = d_b
            cursor = 1      # 记录当前处理的是pi_r中第几个wit
            for w_i in W_q:
                if w_i == w_b:
                    continue
                wit_r_i = pi_r[cursor]
                SMT.verMem(wit_r_i, dig_dict[w_i], u)
                cursor += 1
                s += wit_r_i[-1].dist

                if s>tau:       # flag==2的情况
                    assert pi_r[0] == 2
                    break

            if pi_r[0] == 1:
                assert s <= tau
                Roots.append(u)
    
    # 输出Roots
    # print(Roots)    


    # 验证具体的结果子树
    result_subtree:Dict[int, List[List[int]]] = {}      # 储存每个matched root对应的result subtree
    for u in Roots:
        subtree = []
        for w in W_q:
            MpDag.verify_proof(R[w][u], u, MPDAG_INDEX[w].dig)      # 偷个懒，不从智能合约中取MP-DAG的哈希摘要了
            path = R[w][u].to_path()        # 单条路径
            subtree.append(path)
        result_subtree[u] = subtree

    # 返回
    return Roots, result_subtree






def verify(W_q:List[str], tau:float, w_b:str, VO, R, MPDAG_INDEX:Dict[str, MpDag], INTERVAL_BOUNDS:Dict[str, List[Tuple[float,int,int]]], web3:Web3, contract):
    '''
    用户对返回的结果进行验证

    output:
        Roots
        result_subtree - 每个matched root对应的result subtree
    '''

    # 从区块链中取回W_q中各关键字对应的SMT根哈希
    dig_list = contract.functions.batch_get_ADS(W_q, len(W_q)).call()
    dig_dict = {W_q[i]:dig_list[i] for i in range(len(W_q))}

    Roots = []

    # 验证Bevl_b的头结点
    bevl_b:List[Bevl_Node] = VO[0][0]
    pi_ht = VO[0][1]
    SMT.verMem(pi_ht, dig_dict[w_b], bevl_b[0].key[1])
    for i in range(len(pi_ht)-1):       # 根据merkle path，保证确实是头节点
        assert pi_ht[i].on_path_pos == 0
    

    # 遍历bevl_b，验证每个pi_r
    for r in range(len(bevl_b)):
        if r > 0:
            if bevl_b[r] != "fake":
                assert bevl_b[r].digest() == bevl_b[r-1].ptr
        if r == len(bevl_b) - 1:
            if bevl_b[r] == "fake":
                assert bevl_b[r-1].ptr == bytes(32)
            else:
                assert server.find_tier(INTERVAL_BOUNDS[w_b], tau) < bevl_b[r].key[0]
            continue

        u = bevl_b[r].key[1]
        d_b = bevl_b[r].dist

        
        pi_r = VO[r+1]      # 从VO中取出pi_r

        if pi_r[0] == 0:
            w_i, wit_list = pi_r[1]
            t_i = server.find_tier(INTERVAL_BOUNDS[w_i], tau-d_b)
            # 验证0..t_i所有层都不包含u
            for j in range(0, t_i+1):
                SMT.verNonmem(wit_list[j], dig_dict[w_i], (j, u))
        elif pi_r[0] == 2:
            assert bevl_b[r].dist > tau
        else:
            s = d_b
            cursor = 1      # 记录当前处理的是pi_r中第几个wit
            for w_i in W_q:
                if w_i == w_b:
                    continue
                wit_r_i = pi_r[cursor]
                SMT.verMem(wit_r_i, dig_dict[w_i], u)
                cursor += 1
                s += wit_r_i[-1].dist

                if s > tau:
                    break

            if s <= tau:
                Roots.append(u)
    
    # 输出Roots
    # print(Roots)    


    # 验证具体的结果子树
    result_subtree:Dict[int, List[List[int]]] = {}      # 储存每个matched root对应的result subtree
    for u in Roots:
        subtree = []
        for w in W_q:
            MpDag.verify_proof(R[w][u], u, MPDAG_INDEX[w].dig)      # 偷个懒，不从智能合约中取MP-DAG的哈希摘要了
            path = R[w][u].to_path()        # 单条路径
            subtree.append(path)
        result_subtree[u] = subtree

    # 返回
    return Roots, result_subtree