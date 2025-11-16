from typing import *
import hashlib
from web3 import Web3
import time
from Graph import Graph, Node
from MpDag import mpdag_node
import copy










def get_node(i:int,mpdag:Dict[str, List[mpdag_node]]):
    '''
    给定值i，从MP-DAG索引中查找pos值为i的MP-DAG结点并返回
    暴搜
    '''
    for root_id, tree in mpdag.items():
        for idx in range(len(tree)):
            if tree[idx].pos == i:
                return tree[idx]




def query(G:Graph, index:Dict[str, Dict[str, List[mpdag_node]]], W_q:List[str])->List[List[round]]:
    '''
    服务器执行查询，并对结果做认证。本质是在W_q中各关键字对应的索引上做可认证的求交
    input:
        G
        index
        W_q
    output:
        VO - 可认证求交的证明
    '''

    #  储存证明
    VO = []

    # 选出W_q中前两个关键字，并作可认证的求交
    _VO = []        # 储存前两个关键字可认证求交的证明
    # 从两个关键字对应MP-DAG中，找到各自pos=0的结点，并选择其中更大的一个作为target
    a = W_q[0]      # 关键字a
    b = W_q[1]      # 关键字b
    mpdag_base = None       # 此轮次中提供target的MP-DAG索引
    mpdag_explore = None    # 此轮次中用于搜索target的MP-DAG
    if get_node(0, index[a]).graph_node.id > get_node(0, index[b]).graph_node.id:
        mpdag_base, mpdag_explore = index[a], index[b]
        _VO.append(a)       # 标识求交开始时，哪个关键字为base
    else:
        mpdag_base, mpdag_explore = index[b], index[a]
        _VO.append(b)
    pos_base = 0                # 扫描mpdag_base的游标
    pos_explore = 0             # 扫描mpdag_explore的游标

    
    target:str = get_node(0, mpdag_base).graph_node.id       # 从mpdag_base对应的树找到pos为0的结点作为target
    intermediate = []            # 前两个关键字的中间求交结果
    
    
    while True:
        # print(target)
        # 给定target，在mpdag_explore中寻找对应的lb与ub
        nd_pre:mpdag_node = None
        while pos_explore < sum([len(v) for _, v in mpdag_explore.items()]):
            nd = get_node(pos_explore, mpdag_explore)
            # 记录交集的id
            if nd.graph_node.id == target:
                intermediate.append(target)
            if nd.graph_node.id > target:
                # 生成证明并以round的形式加入_VO
                r = round()
                r.lb = nd_pre.graph_node.id
                r.ub = nd.graph_node.id
                r.target = target
                r.proof_for_lb = prove(mpdag_explore, r.lb)
                r.proof_for_ub = prove(mpdag_explore, r.ub)
                r.proof_for_target = prove(mpdag_base, target)
                _VO.append(r)

                break
            
            nd_pre = nd
            pos_explore += 1
        
        # 求交结束条件：对于target，mpdag_explore在没有找到ub时就到达了末尾
        if pos_explore == sum([len(v) for _, v in mpdag_explore.items()]):
            # 此时为target与lb生成证明
            r = round()
            r.lb = nd_pre.graph_node.id
            r.target = target
            r.proof_for_lb = prove(mpdag_explore, r.lb)
            r.proof_for_target = prove(mpdag_base, target)
            _VO.append(r)
            break
        
        # 切换两个MP-DAG的角色
        mpdag_base, mpdag_explore = mpdag_explore, mpdag_base
        pos_base, pos_explore = pos_explore, pos_base
        # 更新target
        target = r.ub
    
    # 将_VO加入VO
    VO.append(_VO)

    ############ 使用求交的中间结果与其余关键字对应的MP-DAG求交
    if len(W_q) > 2:
        # 取出下一个关键字，并与中间结果可认证求交
        for i in range(2, len(W_q)):
            # 若求交的无中间结果，直接结束
            if len(intermediate) == 0:
                break

            current_w = W_q[i]
            _VO = []
            base = None       # 此轮次中提供target的一方
            explore = None    # 此轮次中用于搜索target的一方
            base_is_list:bool = None    # 标记此轮次中base是否为中间结果list
            if get_node(0, index[current_w]).graph_node.id > intermediate[0]:
                base, explore = index[current_w], intermediate
                base_is_list = False
                _VO.append(current_w)
            else:
                base, explore = intermediate, index[current_w]
                base_is_list = True
                _VO.append("intermediate")
            pos_base = 0                # 扫描base的游标
            pos_explore = 0             # 扫描explore的游标
            intermediate_new = []       # 新的中间求交结果

            if base_is_list:
                target = base[0]
            else:
                target = get_node(0, base).graph_node.id
            
            # 开始求交
            while True:
                # print(target)
                # 给定target，在explore中寻找对应的lb与ub
                id_pre:str = None

                len_of_explore = sum([len(v) for _, v in explore.items()]) if base_is_list else len(explore)

                while pos_explore < len_of_explore:
                    if base_is_list:
                        id = get_node(pos_explore, explore).graph_node.id
                    else:
                        id = explore[pos_explore]

                    # 记录交集的id
                    if id == target:
                        intermediate_new.append(target)
                    if id > target:
                        # 生成证明并以round的形式加入_VO
                        r = round()
                        r.lb = id_pre
                        r.ub = id
                        r.target = target
                        if base_is_list:
                            r.proof_for_lb = prove(explore, r.lb)
                            r.proof_for_ub = prove(explore, r.ub)
                        else:
                            r.proof_for_target = prove(base, target)
                        _VO.append(r)

                        break
                    
                    id_pre = id
                    pos_explore += 1
                
                # 求交结束条件：对于target，mpdag_explore在没有找到ub时就到达了末尾
                if pos_explore == len_of_explore:
                    # 此时为target与lb生成证明
                    r = round()
                    r.lb = id_pre
                    r.target = target
                    if base_is_list:
                        r.proof_for_lb = prove(explore, r.lb)
                    else:
                        r.proof_for_target = prove(base, target)
                    _VO.append(r)
                    break
                
                # 切换两个MP-DAG的角色
                base, explore = explore, base
                pos_base, pos_explore = pos_explore, pos_base
                base_is_list = not base_is_list     # 对标志位取反
                # 更新target
                target = r.ub
                        
            VO.append(_VO)          # 将_VO加入VO
            intermediate = intermediate_new     # 更新中间结果
    
    # 返回VO
    return VO





def query_for_test(G:Graph, index:Dict[str, Dict[str, List[mpdag_node]]], W_q:List[str])->List[List[round]]:
    '''
    服务器执行查询，并对结果做认证。本质是在W_q中各关键字对应的索引上做可认证的求交
    input:
        G
        index
        W_q
    output:
        VO - 可认证求交的证明
    '''

    #  储存证明
    VO = []

    # 选出W_q中前两个关键字，并作可认证的求交
    _VO = []        # 储存前两个关键字可认证求交的证明
    # 从两个关键字对应MP-DAG中，找到各自pos=0的结点，并选择其中更大的一个作为target
    a = W_q[0]      # 关键字a
    b = W_q[1]      # 关键字b
    mpdag_base = None       # 此轮次中提供target的MP-DAG索引
    mpdag_explore = None    # 此轮次中用于搜索target的MP-DAG
    if get_node(0, index[a]).graph_node.id > get_node(0, index[b]).graph_node.id:
        mpdag_base, mpdag_explore = index[a], index[b]
        _VO.append(a)       # 标识求交开始时，哪个关键字为base
    else:
        mpdag_base, mpdag_explore = index[b], index[a]
        _VO.append(b)
    pos_base = 0                # 扫描mpdag_base的游标
    pos_explore = 0             # 扫描mpdag_explore的游标

    
    target:str = get_node(0, mpdag_base).graph_node.id       # 从mpdag_base对应的树找到pos为0的结点作为target
    intermediate = []            # 前两个关键字的中间求交结果
    
    
    while True:
        # print(target)
        # 给定target，在mpdag_explore中寻找对应的lb与ub
        nd_pre:mpdag_node = None
        while pos_explore < sum([len(v) for _, v in mpdag_explore.items()]):
            nd = get_node(pos_explore, mpdag_explore)
            # 记录交集的id
            if nd.graph_node.id == target:
                intermediate.append(target)
            if nd.graph_node.id > target:
                # 生成证明并以round的形式加入_VO
                r = round()
                r.lb = nd_pre.graph_node.id
                r.ub = nd.graph_node.id
                r.target = target
                r.proof_for_lb = prove(mpdag_explore, r.lb)
                r.proof_for_ub = prove(mpdag_explore, r.ub)
                r.proof_for_target = prove(mpdag_base, target)
                _VO.append(r)

                break
            
            nd_pre = nd
            pos_explore += 1
        
        # 求交结束条件：对于target，mpdag_explore在没有找到ub时就到达了末尾
        if pos_explore == sum([len(v) for _, v in mpdag_explore.items()]):
            # 此时为target与lb生成证明
            r = round()
            r.lb = nd_pre.graph_node.id
            r.target = target
            r.proof_for_lb = prove(mpdag_explore, r.lb)
            r.proof_for_target = prove(mpdag_base, target)
            _VO.append(r)
            break
        
        # 切换两个MP-DAG的角色
        mpdag_base, mpdag_explore = mpdag_explore, mpdag_base
        pos_base, pos_explore = pos_explore, pos_base
        # 更新target
        target = r.ub
    
    # 将_VO加入VO
    VO.append(_VO)

    ############ 使用求交的中间结果与其余关键字对应的MP-DAG求交
    if len(W_q) > 2:
        # 取出下一个关键字，并与中间结果可认证求交
        for i in range(2, len(W_q)):
            # 若求交的无中间结果，直接结束
            if len(intermediate) == 0:
                break

            current_w = W_q[i]
            _VO = []
            base = None       # 此轮次中提供target的一方
            explore = None    # 此轮次中用于搜索target的一方
            base_is_list:bool = None    # 标记此轮次中base是否为中间结果list
            if get_node(0, index[current_w]).graph_node.id > intermediate[0]:
                base, explore = index[current_w], intermediate
                base_is_list = False
                _VO.append(current_w)
            else:
                base, explore = intermediate, index[current_w]
                base_is_list = True
                _VO.append("intermediate")
            pos_base = 0                # 扫描base的游标
            pos_explore = 0             # 扫描explore的游标
            intermediate_new = []       # 新的中间求交结果

            if base_is_list:
                target = base[0]
            else:
                target = get_node(0, base).graph_node.id
            
            # 开始求交
            while True:
                # print(target)
                # 给定target，在explore中寻找对应的lb与ub
                id_pre:str = None

                len_of_explore = sum([len(v) for _, v in explore.items()]) if base_is_list else len(explore)

                while pos_explore < len_of_explore:
                    if base_is_list:
                        id = get_node(pos_explore, explore).graph_node.id
                    else:
                        id = explore[pos_explore]

                    # 记录交集的id
                    if id == target:
                        intermediate_new.append(target)
                    if id > target:
                        # 生成证明并以round的形式加入_VO
                        r = round()
                        r.lb = id_pre
                        r.ub = id
                        r.target = target
                        if base_is_list:
                            r.proof_for_lb = prove(explore, r.lb)
                            r.proof_for_ub = prove(explore, r.ub)
                        else:
                            r.proof_for_target = prove(base, target)
                        _VO.append(r)

                        break
                    
                    id_pre = id
                    pos_explore += 1
                
                # 求交结束条件：对于target，mpdag_explore在没有找到ub时就到达了末尾
                if pos_explore == len_of_explore:
                    # 此时为target与lb生成证明
                    r = round()
                    r.lb = id_pre
                    r.target = target
                    if base_is_list:
                        r.proof_for_lb = prove(explore, r.lb)
                    else:
                        r.proof_for_target = prove(base, target)
                    _VO.append(r)
                    break
                
                # 切换两个MP-DAG的角色
                base, explore = explore, base
                pos_base, pos_explore = pos_explore, pos_base
                base_is_list = not base_is_list     # 对标志位取反
                # 更新target
                target = r.ub
                        
            VO.append(_VO)          # 将_VO加入VO
            intermediate = intermediate_new     # 更新中间结果
    
    # 返回VO
    return VO

        
        

class MpDag_proof:
    '''
    MpDag中对元素的证明，证明包含一条merkle path与一个根结点digest列表。
    '''
    # merkle_path:List[mpdag_node] = None
    # root_digest:List[bytes] = None

    def __init__(self) -> None:
        self.merkle_path:List[mpdag_node] = []
        self.root_digest:List[bytes] = []
    
    def size(self) -> int:
        '''
        字节数
        '''
        total_bytes = 0
        total_bytes += len(self.root_digest) * 16
        for nd in self.merkle_path:
            total_bytes = total_bytes + len(nd.children) * 16 + nd.graph_node.__size__() + 8
        
        return total_bytes





class round:
    '''
    储存可认证求交中算法每个轮次的信息及证明
    '''
    # target:str = None
    # lb:str = None
    # ub:str = None
    # proof_for_target:MpDag_proof = None
    # proof_for_lb:MpDag_proof = None
    # proof_for_ub:MpDag_proof = None

    def __init__(self) -> None:
        self.target:int = None
        self.lb:int = None
        self.ub:int = None
        self.proof_for_target:MpDag_proof = None
        self.proof_for_lb:MpDag_proof = None
        self.proof_for_ub:MpDag_proof = None

    def __str__(self) -> str:
        return f"target:{self.target}; lb:{self.lb}; ub:{self.ub}"
    
    def size(self) -> int:
        '''
        计算字节数
        '''
        total_bytes = 12
        if self.proof_for_lb is not None:
            total_bytes += self.proof_for_lb.size()
        if self.proof_for_target is not None:
            total_bytes += self.proof_for_target.size()
        if self.proof_for_ub is not None:
            total_bytes += self.proof_for_ub.size()
        return total_bytes



def prove(mpdag:Dict[str, List[mpdag_node]], id:str)->MpDag_proof:
    '''
    根据MP-DAG索引，找到id对应的MP-DAG结点，并为其做证明。
    '''
    # 从MP-DAG中找到id所在的位置(root_id, idx)
    root_id:str = None
    idx:int = 0
    for r, tree in mpdag.items():
        for i in range(len(tree)):
            if tree[i].graph_node.id == id:
                root_id = r
                idx = i
                break
    
    # 递归地构造merkle证明
    merkle_path = []
    merkle_prove(mpdag[root_id], 0, idx, merkle_path)

    proof = MpDag_proof()
    proof.merkle_path = merkle_path
    # 构造root_digest，把root_id对应的那个位置置为None
    for r, tree in mpdag.items():
        if r == root_id:
            proof.root_digest.append(None)
        else:
            proof.root_digest.append(tree[0].digest)

    return proof



def merkle_prove(tree: List[mpdag_node], current_idx:int, target_idx:int, merkle_path:List[mpdag_node])->bool:
    '''
    递归地构造merkle证明。
    具体地，对每个结点，首先判断是否on-path（只要有一个子结点on-path，则当前结点也on-path）
    对于on-path的结点，将此结点连同其子结点的digest加入证明

    input:
        current_idx - 当前结点在tree数组中的下标
        target_idx - 目标结点在tree数组中的下标
        merkle_path - 储存merkle path上的mp-dag结点。根结点储存在最后一位
    output:
        当前结点是否on path
    '''

    # 递归边界：找到目标id
    if current_idx == target_idx:
        # 将当前结点加入merkle_path。这里需要判断children字段
        if len(tree[current_idx].children) == 0:
            merkle_path.append(tree[current_idx])
        else:
            children_digest = []
            for i in tree[current_idx].children:
                children_digest.append(tree[i].digest)
            nd = copy.deepcopy(tree[current_idx])
            nd.children = children_digest
            merkle_path.append(nd)
        return True
    
    # 判断子结点是否on-path
    for i in range(len(tree[current_idx].children)):
        child = tree[current_idx].children[i]
        # on-path，将当前结点修改后加入merkle_path（将children中的索引替换为digest）
        if merkle_prove(tree, child, target_idx, merkle_path):
            nd:mpdag_node = copy.deepcopy(tree[current_idx])
            nd.children = [tree[c].digest for c in tree[current_idx].children]
            nd.children[i] = len(merkle_path)
            merkle_path.append(nd)
            return True

    return False
    



def get_correct_results(W_q:List[str], index:Dict[str, Dict[str, List[mpdag_node]]]):
    '''
    给定一个查询，计算其标准结果
    '''

    intersection = []       # 储存交集
    w = W_q[0]
    for _, node_list in index[w].items():
        for nd in node_list:
            intersection.append(nd.graph_node.id)

    for i in range(1, len(W_q)):
        w_i = W_q[i]
        l = []
        for _, node_list in index[w_i].items():
            for nd in node_list:
                l.append(nd.graph_node.id)
        intersection = [x for x in intersection if x in l]
    
    return intersection