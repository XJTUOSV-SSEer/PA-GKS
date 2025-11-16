from cgi import print_arguments
from copy import copy, deepcopy
import owner
from Bevl import Bevl_Node
from Graph import Graph, Node
import hashlib
from pygm import SortedList
from SMT import SMT_Node, SMT
from typing import *
import math
from MpDag import MpDag, MpDag_Node, MpDag_proof
import bisect


def find_tier(interval_bounds:List[Tuple[float,int,int]], d:float):
    '''
    判断哪个距离区间恰好cover距离d，即距离d属于哪个tier
    '''

    bounds = [x[0] for x in interval_bounds]
    idx = bisect.bisect_right(bounds, d) - 1        # 用二分找到所属的tier
    return idx


def count(interval_bounds:List[Tuple[float,int,int]], t:int)->int:
    '''
    计算tier 0 - tier t所有tier中的bevl结点数量
    '''
    c = 0
    for i in range(0, t+1):
        _, lb, ub = interval_bounds[i]
        if lb is None or ub is None:
            continue
        c = c + (ub-lb+1)       # 此tier中bevl结点的数量
    
    return c






def search_old(W_q:List[str], tau:float, PGM_INDEX:Dict[str, SortedList], BEVL:Dict[str, List[Bevl_Node]], Tree:Dict[str, SMT], 
            MPDAG_INDEX:Dict[str, MpDag], INTERVAL_BOUNDS:Dict[str, List[Tuple[float,int,int]]]):
    '''
    服务器进行搜索

    input:
        W_q - 被查询的关键词列表
        PGM_INDEX - w -> pgm index
        BEVL - w -> bevl
        Tree - w -> smt
        MPDAT_INDEX - w->mpdag index
        INTERVAL_BOUNDS - w->interval bounds
    '''

    # 挑选查询的基准关键词w_b
    w_b:str = None
    min_len = math.inf
    for w in W_q:
        current_len = count(INTERVAL_BOUNDS[w], find_tier(INTERVAL_BOUNDS[w], tau))
        if current_len < min_len:
            min_len = current_len
            w_b = w
    
    # 开始查询
    vn = min_len        # Bevl_wb中需要搜索的范围
    VO = []
    Roots = []
    R:Dict[str, Dict[int, MpDag_proof]] = {}        # 储存关键字对应的mpdag index中，各个matched roots对应的证明

    # 为Bevl_wb的首元素生成默克尔证明
    bevl_b = BEVL[w_b]      # w_b对应的bevl列表
    pi_ht = Tree[w_b].proMem(0, bevl_b)     
    if vn+1 <= len(bevl_b):
        VO.append((bevl_b[0:vn+1], pi_ht))          # 只需要返回前vn+1个元素
    else:                                           # 若无法找到边界，需要引入fake结点
        tmp = deepcopy(bevl_b)
        tmp.append("fake")
        VO.append((tmp, pi_ht))

    

    
    for r in range(vn):
        u:int = bevl_b[r].key[1]       # 当前迭代中的顶点id
        d_b = bevl_b[r].dist           # 当前顶点到w_b的距离
    
        if d_b > tau:       # 特殊情况：d_b > tau，跳过
            pi_r = None
            VO.append(pi_r)
            continue

        pi_r = [1]
        s = d_b
        for w in W_q:
            if w == w_b:
                continue

            t_i = find_tier(INTERVAL_BOUNDS[w], tau-d_b)

            bevl_i = BEVL[w]        # w对应的bevl
            pgm_index_w = PGM_INDEX[w]

            # 判断是否存在j in [0:t_i], 满足(j,u) in Bev_i
            ub_list = []
            for j in range(0, t_i+1):
                _, lb, ub = pgm_index_w.approximate_rank(j*4294967296 + u)      # 预测复合键(t_i, u)在bevl_wi中的位置
                ub = ub-1       # 返回的ub是exclusive
                # 二分搜索bevl_i[lb:ub]，尝试寻找key为u的bevl tuple
                target = -1         # u在bevl_i中的索引
                while lb <= ub:  
                    mid = (lb + ub) // 2  # 计算中间索引
                    if bevl_i[mid].key == (j, u):
                        target = mid  # 找到目标值与对应索引
                        break
                    elif bevl_i[mid].key < (j, u):
                        lb = mid + 1  # 目标在右半部分
                    else:
                        ub = mid - 1  # 目标在左半部分
                
                if target >= 0:      # 若找到目标，直接退出
                    break
                else:               # 未找到目标，将本轮的ub缓存
                    ub_list.append(ub)

            
            # 生成证明
            if target >= 0:         # bevl_i中包含u
                d_i = bevl_i[target].dist
                s += d_i        # 更新得分s
                wit_r_i = Tree[w].proMem(target, bevl_i)
                pi_r.append(wit_r_i)
            else:                   # bevl_i中不包含u
                pi_r = [0]

                # 对j in [0:t_i]，为所有(j,u)生成不存在证明
                wit_list = []       # 缓存对每个(j,u)的不存在证明
                for j in range(t_i + 1):
                    # 一般情况下，此时恰好有bevl[ub] < u < bevl[lb]，且lb = ub+1；
                    # 特殊情况下，若ub==-1，则说明u小于所有元素；若ub==i，说明u大于所有元素
                    wit_r_j = Tree[w].proNonmem(ub_list[j], bevl_i)
                    wit_list.append(wit_r_j)
                pi_r.append((w, wit_list))       # 证明中，要指明u不存在于哪个关键字的bevl
                break
            
            if s > tau:
                pi_r[0] = 2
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





def search(W_q:List[str], tau:float, PGM_INDEX:Dict[str, SortedList], BEVL:Dict[str, List[Bevl_Node]], Tree:Dict[str, SMT], 
            MPDAG_INDEX:Dict[str, MpDag], INTERVAL_BOUNDS:Dict[str, List[Tuple[float,int,int]]]):
    '''
    服务器进行搜索

    input:
        W_q - 被查询的关键词列表
        PGM_INDEX - w -> pgm index
        BEVL - w -> bevl
        Tree - w -> smt
        MPDAT_INDEX - w->mpdag index
        INTERVAL_BOUNDS - w->interval bounds
    '''

    # 挑选查询的基准关键词w_b
    w_b:str = None
    min_len = math.inf
    for w in W_q:
        current_len = count(INTERVAL_BOUNDS[w], find_tier(INTERVAL_BOUNDS[w], tau))
        if current_len < min_len:
            min_len = current_len
            w_b = w
    
    # 开始查询
    vn = min_len        # Bevl_wb中需要搜索的范围
    VO = []
    Roots = []
    R:Dict[str, Dict[int, MpDag_proof]] = {}        # 储存关键字对应的mpdag index中，各个matched roots对应的证明

    # 为Bevl_wb的首元素生成默克尔证明
    bevl_b = BEVL[w_b]      # w_b对应的bevl列表
    pi_ht = Tree[w_b].proMem(0, bevl_b)     
    if vn+1 <= len(bevl_b):
        VO.append((bevl_b[0:vn+1], pi_ht))          # 只需要返回前vn+1个元素
    else:                                           # 若无法找到边界，需要引入fake结点
        tmp = deepcopy(bevl_b)
        tmp.append("fake")
        VO.append((tmp, pi_ht))

    

    
    for r in range(vn):
        u:int = bevl_b[r].key[1]       # 当前迭代中的顶点id
        d_b = bevl_b[r].dist           # 当前顶点到w_b的距离

        pi_r = [1]
        s = d_b

        if d_b > tau:       # 特殊情况：d_b > tau，跳过
            pi_r = [2]
            VO.append(pi_r)
            continue

        for w in W_q:
            if w == w_b:
                continue

            t_i = find_tier(INTERVAL_BOUNDS[w], tau-d_b)

            bevl_i = BEVL[w]        # w对应的bevl
            pgm_index_w = PGM_INDEX[w]

            # 判断是否存在j in [0:t_i], 满足(j,u) in Bev_i
            ub_list = []
            for j in range(0, t_i+1):
                _, lb, ub = pgm_index_w.approximate_rank(j*4294967296 + u)      # 预测复合键(j, u)在bevl_wi中的位置
                ub = ub-1       # 返回的ub是exclusive
                # 二分搜索bevl_i[lb:ub]，尝试寻找key为u的bevl tuple
                target = -1         # u在bevl_i中的索引
                while lb <= ub:  
                    mid = (lb + ub) // 2  # 计算中间索引
                    if bevl_i[mid].key == (j, u):
                        target = mid  # 找到目标值与对应索引
                        break
                    elif bevl_i[mid].key < (j, u):
                        lb = mid + 1  # 目标在右半部分
                    else:
                        ub = mid - 1  # 目标在左半部分
                
                if target >= 0:      # 若找到目标，直接退出
                    break
                else:               # 未找到目标，将本轮的ub缓存
                    ub_list.append(ub)

            
            # 生成证明
            if target >= 0:         # bevl_i中包含u
                d_i = bevl_i[target].dist
                s += d_i        # 更新得分s
                wit_r_i = Tree[w].proMem(target, bevl_i)
                pi_r.append(wit_r_i)
            else:                   # bevl_i中不包含u
                pi_r = [0]

                # 对j in [0:t_i]，为所有(j,u)生成不存在证明
                wit_list = []       # 缓存对每个(j,u)的不存在证明
                for j in range(t_i + 1):
                    # 一般情况下，此时恰好有bevl[ub] < u < bevl[lb]，且lb = ub+1；
                    # 特殊情况下，若ub==-1，则说明u小于所有元素；若ub==i，说明u大于所有元素
                    wit_r_j = Tree[w].proNonmem(ub_list[j], bevl_i)
                    wit_list.append(wit_r_j)
                pi_r.append((w, wit_list))       # 证明中，要指明u不存在于哪个关键字的bevl
                break
            
            if s > tau:
                break
        
        if pi_r[0] == 1 and s <= tau:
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
        
                


def search_for_test(W_q:List[str], tau:float, PGM_INDEX:Dict[str, SortedList], BEVL:Dict[str, List[Bevl_Node]], Tree:Dict[str, SMT], 
            MPDAG_INDEX:Dict[str, MpDag], INTERVAL_BOUNDS:Dict[str, List[Tuple[float,int,int]]]):
    '''
    服务器进行搜索

    input:
        W_q - 被查询的关键词列表
        PGM_INDEX - w -> pgm index
        BEVL - w -> bevl
        Tree - w -> smt
        MPDAT_INDEX - w->mpdag index
        INTERVAL_BOUNDS - w->interval bounds
    '''

    # 挑选查询的基准关键词w_b
    w_b:str = None
    min_len = math.inf
    for w in W_q:
        print(INTERVAL_BOUNDS[w])
        current_len = count(INTERVAL_BOUNDS[w], find_tier(INTERVAL_BOUNDS[w], tau))
        if current_len < min_len:
            min_len = current_len
            w_b = w
    
    # 开始查询
    vn = min_len        # Bevl_wb中需要搜索的范围
    VO = []
    Roots = []
    R:Dict[str, Dict[int, MpDag_proof]] = {}        # 储存关键字对应的mpdag index中，各个matched roots对应的证明

    # 为Bevl_wb的首元素生成默克尔证明
    bevl_b = BEVL[w_b]      # w_b对应的bevl列表
    pi_ht = Tree[w_b].proMem(0, bevl_b)     
    if vn+1 <= len(bevl_b):
        VO.append((bevl_b[0:vn+1], pi_ht))          # 只需要返回前vn+1个元素
    else:                                           # 若无法找到边界，需要引入fake结点
        tmp = deepcopy(bevl_b)
        tmp.append("fake")
        VO.append((tmp, pi_ht))

    

    
    for r in range(vn):
        u:int = bevl_b[r].key[1]       # 当前迭代中的顶点id
        d_b = bevl_b[r].dist           # 当前顶点到w_b的距离

        pi_r = [1]
        s = d_b

        if d_b > tau:       # 特殊情况：d_b > tau，跳过
            pi_r = [2]
            VO.append(pi_r)
            continue

        for w in W_q:
            if w == w_b:
                continue

            t_i = find_tier(INTERVAL_BOUNDS[w], tau-d_b)

            bevl_i = BEVL[w]        # w对应的bevl
            pgm_index_w = PGM_INDEX[w]

            # 判断是否存在j in [0:t_i], 满足(j,u) in Bev_i
            ub_list = []
            for j in range(0, t_i+1):
                _, lb, ub = pgm_index_w.approximate_rank(j*4294967296 + u)      # 预测复合键(j, u)在bevl_wi中的位置
                ub = ub-1       # 返回的ub是exclusive
                # 二分搜索bevl_i[lb:ub]，尝试寻找key为u的bevl tuple
                target = -1         # u在bevl_i中的索引
                while lb <= ub:  
                    mid = (lb + ub) // 2  # 计算中间索引
                    if bevl_i[mid].key == (j, u):
                        target = mid  # 找到目标值与对应索引
                        break
                    elif bevl_i[mid].key < (j, u):
                        lb = mid + 1  # 目标在右半部分
                    else:
                        ub = mid - 1  # 目标在左半部分
                
                if target >= 0:      # 若找到目标，直接退出
                    break
                else:               # 未找到目标，将本轮的ub缓存
                    ub_list.append(ub)

            
            # 生成证明
            if target >= 0:         # bevl_i中包含u
                d_i = bevl_i[target].dist
                s += d_i        # 更新得分s
                wit_r_i = Tree[w].proMem(target, bevl_i)
                pi_r.append(wit_r_i)
            else:                   # bevl_i中不包含u
                pi_r = [0]

                # 对j in [0:t_i]，为所有(j,u)生成不存在证明
                wit_list = []       # 缓存对每个(j,u)的不存在证明
                for j in range(t_i + 1):
                    # 一般情况下，此时恰好有bevl[ub] < u < bevl[lb]，且lb = ub+1；
                    # 特殊情况下，若ub==-1，则说明u小于所有元素；若ub==i，说明u大于所有元素
                    wit_r_j = Tree[w].proNonmem(ub_list[j], bevl_i)
                    wit_list.append(wit_r_j)
                pi_r.append((w, wit_list))       # 证明中，要指明u不存在于哪个关键字的bevl
                break
            
            if s > tau:
                break
        
        if pi_r[0] == 1 and s <= tau:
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






def get_correct_results(W_q:List[str], BEVL:Dict[str, List[Bevl_Node]], tau):
    '''
    给定一个查询，计算所有matched且得分小于等于tau的roots
    '''

    intersection = [x.key[1] for x in BEVL[W_q[0]]]       # 储存交集

    for i in range(1, len(W_q)):
        w_i = W_q[i]
        l = [x.key[1] for x in BEVL[w_i]]
        intersection = [x for x in intersection if x in l]
    
    valid_roots = []
    # 筛选得分小于等于tau的
    for u in intersection:
        s = 0
        for w in W_q:
            target = next((nd for nd in BEVL[w] if nd.key[1]==u), None)
            s += target.dist
        
        if s <= tau:
            valid_roots.append(u)
    
    return valid_roots





