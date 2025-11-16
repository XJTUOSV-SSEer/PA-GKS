import owner
from Bevl import Bevl_Node
from Graph import Graph, Node
import hashlib
from pygm import SortedList
from SMT import SMT_Node, SMT
from typing import *
import math
from MpDag import MpDag, MpDag_Node, MpDag_proof


def search(W_q:List[str], PGM_INDEX:Dict[str, SortedList], BEVL:Dict[str, List[Bevl_Node]], Tree:Dict[str, SMT], 
            MPDAG_INDEX:Dict[str, MpDag]):
    '''
    服务器进行搜索

    input:
        W_q - 被查询的关键词列表
        PGM_INDEX - w -> pgm index
        BEVL - w -> bevl
        Tree - w -> smt
        MPDAT_INDEX - w->mpdag index
    '''

    # 挑选查询的基准关键词w_b
    w_b:str = None
    min_len = math.inf
    for w in W_q:
        if len(BEVL[w]) < min_len:
            min_len = len(BEVL[w])
            w_b = w
    
    # 开始查询
    VO = []
    Roots = []
    R:Dict[str, Dict[int, MpDag_proof]] = {}        # 储存关键字对应的mpdag index中，各个matched roots对应的证明

    # 为Bevl_wb的首元素生成默克尔证明
    bevl_b = BEVL[w_b]      # w_b对应的bevl列表
    pi_ht = Tree[w_b].proMem(0, bevl_b)
    VO.append((bevl_b, pi_ht))

    
    for r in range(len(bevl_b)):
        u:int = bevl_b[r].key       # 当前迭代中的顶点id
        pi_r = [1]
        for w in W_q:
            if w == w_b:
                continue

            bevl_i = BEVL[w]        # w对应的bevl
            pgm_index_w = PGM_INDEX[w]
            _, lb, ub = pgm_index_w.approximate_rank(u)      # 预测u在bevl_wi中的位置
            ub = ub-1       # 返回的ub是exclusive

            # 二分搜索bevl_i[lb:ub]，尝试寻找key为u的bevl tuple
            target = -1         # u在bevl_i中的索引
            while lb <= ub:  
                mid = (lb + ub) // 2  # 计算中间索引
                if bevl_i[mid].key == u:
                    target = mid  # 找到目标值与对应索引
                    break
                elif bevl_i[mid].key < u:
                    lb = mid + 1  # 目标在右半部分
                else:
                    ub = mid - 1  # 目标在左半部分
            
            # 生成证明
            if target >= 0:         # bevl_i中包含u
                wit_r_i = Tree[w].proMem(target, bevl_i)
                pi_r.append(wit_r_i)
            else:                   # bevl_i中不包含u
                pi_r = [0]

                # 一般情况下，此时恰好有bevl[ub] < u < bevl[lb]，且lb = ub+1；
                # 特殊情况下，若ub==-1，则说明u小于所有元素；若ub==i，说明u大于所有元素
                wit_r_i = Tree[w].proNonmem(ub, bevl_i)
                pi_r.append((w, wit_r_i))       # 证明中，要指明u不存在于哪个关键字的bevl
                break
        
        if pi_r[0] == 1:
            Roots.append(u)
        VO.append(pi_r)

    
    
    for w in W_q:
        # 对每个匹配的路径，从MP-DAG中找对应的结果子树
        # 遍历MP-DAG，确定每个root对应于MP-DAG中哪颗子树
        location:Dict[int, (int, int)] = {}        # 对于Roots中的一个顶点，维护其在MP-DAG中所属子树的根结点root_id与在子树中的位置idx
        Roots_set = set(Roots)      # 将Roots转换为集合，加速存在性判断
        for i, list_mpdag_node in MPDAG_INDEX[w].forest.items():
            for j in range(len(list_mpdag_node)):
                nd = list_mpdag_node[j]
                if nd.graph_node.id in Roots_set:
                    location[nd.graph_node.id] = (i, j)
        
        # 为Roots中每个matched roots，生成MP-DAG中的证明（同时也是一条路径）
        pi_w = {}
        for u in Roots:
            root_id, idx = location[u]
            wit = MPDAG_INDEX[w].prove(root_id, idx)
            pi_w[u] = wit
        
        R[w] = pi_w


    return VO, R, w_b





def search_for_test(W_q:List[str], PGM_INDEX:Dict[str, SortedList], BEVL:Dict[str, List[Bevl_Node]], Tree:Dict[str, SMT], 
            MPDAG_INDEX:Dict[str, MpDag]):
    '''
    服务器进行搜索

    input:
        W_q - 被查询的关键词列表
        PGM_INDEX - w -> pgm index
        BEVL - w -> bevl
        Tree - w -> smt
        MPDAT_INDEX - w->mpdag index
    '''

    # 挑选查询的基准关键词w_b
    w_b:str = None
    min_len = math.inf
    for w in W_q:
        if len(BEVL[w]) < min_len:
            min_len = len(BEVL[w])
            w_b = w
    
    # 开始查询
    VO = []
    Roots = []
    R:Dict[str, Dict[int, MpDag_proof]] = {}        # 储存关键字对应的mpdag index中，各个matched roots对应的证明

    # 为Bevl_wb的首元素生成默克尔证明
    bevl_b = BEVL[w_b]      # w_b对应的bevl列表
    pi_ht = Tree[w_b].proMem(0, bevl_b)
    VO.append((bevl_b, pi_ht))

    
    for r in range(len(bevl_b)):
        u:int = bevl_b[r].key       # 当前迭代中的顶点id
        pi_r = [1]
        for w in W_q:
            if w == w_b:
                continue

            bevl_i = BEVL[w]        # w对应的bevl
            pgm_index_w = PGM_INDEX[w]
            _, lb, ub = pgm_index_w.approximate_rank(u)      # 预测u在bevl_wi中的位置
            ub = ub-1       # 返回的ub是exclusive

            # 二分搜索bevl_i[lb:ub]，尝试寻找key为u的bevl tuple
            target = -1         # u在bevl_i中的索引
            while lb <= ub:  
                mid = (lb + ub) // 2  # 计算中间索引
                if bevl_i[mid].key == u:
                    target = mid  # 找到目标值与对应索引
                    break
                elif bevl_i[mid].key < u:
                    lb = mid + 1  # 目标在右半部分
                else:
                    ub = mid - 1  # 目标在左半部分
            
            # 生成证明
            if target >= 0:         # bevl_i中包含u
                wit_r_i = Tree[w].proMem(target, bevl_i)
                pi_r.append(wit_r_i)
            else:                   # bevl_i中不包含u
                pi_r = [0]

                # 一般情况下，此时恰好有bevl[ub] < u < bevl[lb]，且lb = ub+1；
                # 特殊情况下，若ub==-1，则说明u小于所有元素；若ub==i，说明u大于所有元素
                wit_r_i = Tree[w].proNonmem(ub, bevl_i)
                pi_r.append((w, wit_r_i))       # 证明中，要指明u不存在于哪个关键字的bevl
                break
        
        if pi_r[0] == 1:
            Roots.append(u)
        VO.append(pi_r)

    print("produce VO")
    
    for w in W_q:
        # 对每个匹配的路径，从MP-DAG中找对应的结果子树
        # 遍历MP-DAG，确定每个root对应于MP-DAG中哪颗子树
        location:Dict[int, (int, int)] = {}        # 对于Roots中的一个顶点，维护其在MP-DAG中所属子树的根结点root_id与在子树中的位置idx
        Roots_set = set(Roots)      # 将Roots转换为集合，加速存在性判断
        for i, list_mpdag_node in MPDAG_INDEX[w].forest.items():
            for j in range(len(list_mpdag_node)):
                nd = list_mpdag_node[j]
                if nd.graph_node.id in Roots_set:
                    location[nd.graph_node.id] = (i, j)
        
        # 为Roots中每个matched roots，生成MP-DAG中的证明（同时也是一条路径）
        pi_w = {}
        for u in Roots:
            root_id, idx = location[u]
            wit = MPDAG_INDEX[w].prove(root_id, idx)
            pi_w[u] = wit
        
        R[w] = pi_w


    return VO, R, w_b
        
                






def get_correct_results(W_q:List[str], BEVL:Dict[str, List[Bevl_Node]]):
    '''
    给定一个查询，计算其标准结果
    '''

    intersection = [x.key for x in BEVL[W_q[0]]]       # 储存交集

    for i in range(1, len(W_q)):
        w_i = W_q[i]
        l = [x.key for x in BEVL[w_i]]
        intersection = [x for x in intersection if x in l]
    
    return intersection





