from typing import *
from Graph import Graph, Node
import hashlib
from web3 import Web3
import random
from server import round, MpDag_proof
from MpDag import mpdag_node






def verify_proof(pi:MpDag_proof, id:str, digest_w:bytes):
    '''
    对round中的单个证明做验证。
    首先验证merkle proof，保证merkle证明是针对id的。由于是单条路径，因此无需递归求解，直接遍历列表即可
    然后，通过与链上的digest_w对比，确保merkle_path的根哈希是正确的
    '''
    merkle_path = pi.merkle_path
    root_digest = pi.root_digest

    assert merkle_path[0].graph_node.id == id

    # merkle_path根哈希
    current_digest = None
    for i in range(len(merkle_path)):
        nd = merkle_path[i]
        # 叶结点
        if i == 0:
            current_digest = nd.get_digest(nd.children)

        else:
            children = nd.children
            for j in range(len(children)):
                if type(children[j]) is int:
                    children[j] = current_digest
                    break
            current_digest = nd.get_digest(children)
    
    # current_digest与其他子树根哈希级联求哈希，并将结果与digest_w对比
    for i in range(len(root_digest)):
        if root_digest[i] is None:
            root_digest[i] = current_digest
            break
    
    msg = b''.join(root_digest)
    m = hashlib.sha256()
    m.update(msg)
    assert m.digest() == digest_w
    


    




def verify(VO:List[List[round]], W_q:List[str], web3:Web3, contract):
    '''
    用户对返回的结果验证
    '''

    # 从区块链中取回W_q中各关键字的digest
    digest_list = contract.functions.batch_get_ADS(W_q, len(W_q)).call()
    digest_map = {W_q[i]:digest_list[i] for i in range(len(W_q))}
    
    ############################# 验证VO #################################
    # 首先验证前两个关键字的求交结果
    base_w = W_q[0]         # 用作base的关键字
    explore_w = W_q[1]      # 用作explore的关键字
    _VO = VO[0]
    if _VO[0] != base_w:
        base_w, explore_w = explore_w, base_w
    
    intermediate = []
    del _VO[0]
    # 遍历每个轮次并验证
    for i in range(len(_VO)):
        r = _VO[i]          # 当前轮次

        # 若当前轮次不是第一个，检查target是否为上一轮的ub；否则，确认target为base的第一个元素
        if i != 0:
            assert r.target == _VO[i-1].ub
        else:
            assert r.proof_for_target.merkle_path[0].pos == 0

        # 对于最后一个r（即，没有ub），特殊处理
        if i == len(_VO) - 1:
            assert r.lb <= r.target
            verify_proof(r.proof_for_lb, r.lb, digest_map[explore_w])
            verify_proof(r.proof_for_target, r.target, digest_map[base_w])
        else:
            # 验证 lb <= target < ub
            assert r.lb <= r.target and r.ub > r.target
            # 验证lb与ub的pos连续
            assert r.proof_for_lb.merkle_path[0].pos + 1 == r.proof_for_ub.merkle_path[0].pos
            # 验证lb, ub, target的merkle proof
            verify_proof(r.proof_for_lb, r.lb, digest_map[explore_w])
            verify_proof(r.proof_for_ub, r.ub, digest_map[explore_w])
            verify_proof(r.proof_for_target, r.target, digest_map[base_w])
        
        # 得到交集
        if r.lb == r.target:
            intermediate.append(r.target)
            
        # 切换base_w与explore_w的角色
        base_w, explore_w = explore_w, base_w
    

    # 验证中间结果与其余关键字的求交结果
    ############ 使用求交的中间结果与其余关键字对应的MP-DAG求交
    if len(W_q) > 2:
        # 取出下一个关键字，并与中间结果可认证求交
        for i in range(1, len(VO)):
            # 若求交的无中间结果，直接结束
            if len(intermediate) == 0:
                break

            _VO = VO[i]
            
            current_w = W_q[i+1]
            # 标记此轮次中base是否为中间结果list
            base_is_list:bool = False if _VO[0] == current_w else True
            del _VO[0]

            intermediate_new = []       # 新的中间求交结果

            # 遍历每个轮次并验证
            for i in range(len(_VO)):
                r = _VO[i]          # 当前轮次

                # 若当前轮次不是第一个，检查target是否为上一轮的ub；否则，确认target为base的第一个元素
                if i != 0:
                    assert r.target == _VO[i-1].ub
                else:
                    if not base_is_list:
                        assert r.proof_for_target.merkle_path[0].pos == 0

                # 对于最后一个r（即，没有ub），特殊处理
                if i == len(_VO) - 1:
                    assert r.lb <= r.target
                    if base_is_list:
                        verify_proof(r.proof_for_lb, r.lb, digest_map[current_w])
                    else:
                        verify_proof(r.proof_for_target, r.target, digest_map[current_w])
                else:
                    # 验证 lb <= target < ub
                    assert r.lb <= r.target and r.ub > r.target
                    # 验证lb与ub是否pos连续
                    if base_is_list:
                        assert r.proof_for_lb.merkle_path[0].pos + 1 == r.proof_for_ub.merkle_path[0].pos
                    # 验证lb, ub, target的merkle proof
                    if base_is_list:
                        verify_proof(r.proof_for_lb, r.lb, digest_map[current_w])
                        verify_proof(r.proof_for_ub, r.ub, digest_map[current_w])
                    else:
                        verify_proof(r.proof_for_target, r.target, digest_map[current_w])
                
                # 得到交集
                if r.lb == r.target:
                    intermediate_new.append(r.target)

                base_is_list = not base_is_list

            # 更新中间结果
            intermediate = intermediate_new
    
    # print(f"交集：{intermediate}")
    return intermediate