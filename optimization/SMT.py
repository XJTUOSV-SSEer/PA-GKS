import hashlib
from typing import *
from collections import deque
from Bevl import Bevl_Node



class SMT_Node:
    '''
    排序默克尔树SMT中的node
    '''

    # children:List[int] - 子结点在tree数组中的索引。若为None，表示没有子结点
    # dig - 当前结点的哈希摘要。对于非叶结点，定义为 H(dig1||dig2||...||dig_n)，其中dig_i为第i个子结点的哈希摘要；
    # 对于叶结点，定义为BEVL中元素的哈希摘要
    def __init__(self, children:List[int], children_digest:List[bytes]) -> None:
        '''
        input:
            children - 子结点在tree数组中的索引
            dig - 结点的哈希摘要
        '''
        self.children: List[int] = children
        # 计算哈希摘要。
        if self.children is None:
            self.dig:bytes = children_digest[0]
        else:
            msg = b"".join(children_digest)
            m = hashlib.sha256()
            m.update(msg)
            self.dig:bytes = m.digest()
    
    def __size__(self):
        '''
        返回结点的大小（字节数）
        '''
        total_bytes = 16
        if self.children is not None:
            total_bytes += len(self.children)*4
        return total_bytes
        




class Witness_Node:
    '''
    SMT证明（一条从根结点到叶结点的路径）中的结点
    '''
    # children_digest:List[bytes] - 子结点的哈希摘要
    # on_path_pos:int - 标识第on_path_pos个子结点on path from root to target
    def __init__(self, children_digest, on_path_pos) -> None:
        self.children_digest:List[bytes] = children_digest
        self.on_path_pos:int = on_path_pos
    
    def size(self) -> int:
        '''
        该结点的字节数
        '''
        return len(self.children_digest) * 16
    

def witness_size(wit:List[Witness_Node], flag:int):
    '''
    计算一个SMT witness的size。
    input:
        flag - 若为0，说明wit是NonMemWit；否则，wit是MemWit
    '''

    total_bytes = 0
    if flag == 0:
        for i in range(len(wit)-2):
            total_bytes += wit[i].size()
        total_bytes = total_bytes + 2*28        # 末尾两个bevl节点的size
    elif flag == 1:
        for i in range(len(wit)-1):
            total_bytes += wit[i].size()
        total_bytes = total_bytes + 28        # 末尾一个bevl节点的size
    return total_bytes


        
class SMT:
    # tree_array:List[SMT_Node] - 使用数组静态地储存SMT。数组中最后一个结点为根结点

    def __init__(self, bevl:List[Bevl_Node], m:int) -> None:
        '''
        给定某关键字的BEVL列表（已排序），构造对应的SMT
        input:
            bevl - BEVL列表
            m - SMT的way
        '''
        self.tree_array:List[SMT_Node] = []

        # 自底向上地构造m-路SMT。使用2个队列辅助。
        current_nodes = deque()     # 当前迭代中，尚不存在parent的结点在tree_array中的索引
        new_nodes = deque()         # 当前迭代中，生成的新结点在tree_array中的索引
        # 首先为BEVL中的所有元素构造叶结点，并将叶结点在tree_array数组中的索引加入队列
        for i in range(len(bevl)):
            if i == 0:
                leaf = SMT_Node(None, [bevl[i].digest()])
            else:
                leaf = SMT_Node(None, [bevl[i-1].ptr])       # 借助bevl元素中的哈希指针，减少重复的哈希运算
            self.tree_array.append(leaf)
            current_nodes.append(i)
        
        # 自底向上地构造SMT
        # 每轮迭代中，每次贪心地从current_nodes出队m个结点，构造父结点并加入tree_array，然后更新new_nodes
        # 迭代中，当current_nodes中的元素数量少于m个时，将new_nodes中的元素flush到current_nodes中，进行下一轮迭代
        # 若迭代开始时，current_nodes中元素数量已经少于m个，构造根结点
        while len(current_nodes) > 0:
            # 只剩根结点
            if len(current_nodes) == 1:
                break
            # current_nodes不足m个，构造根结点
            elif len(current_nodes) < m:
                children:List[int] = []
                children_digest:List[bytes] = []
                while current_nodes:
                    child_id:int = current_nodes.popleft()      # 结点在tree数组中的索引
                    children.append(child_id)
                    children_digest.append(self.tree_array[child_id].dig)
                nd = SMT_Node(children, children_digest)
                self.tree_array.append(nd)
                current_nodes.append(len(self.tree_array)-1)
            else:
                # 从current_nodes中，每次尽可能地取出m个结点，构造父结点
                while len(current_nodes) >= m:
                    children:List[int] = []
                    children_digest:List[bytes] = []
                    for i in range(m):
                        child_id:int = current_nodes.popleft()      # 结点在tree数组中的索引
                        children.append(child_id)
                        children_digest.append(self.tree_array[child_id].dig)
                    nd = SMT_Node(children, children_digest)        # 新结点
                    self.tree_array.append(nd)
                    new_nodes.append(len(self.tree_array)-1)
                
                # 将new_nodes中的结点索引全部合并到current_nodes中（需要置于队列前）
                current_nodes.extendleft(reversed(new_nodes))
                new_nodes.clear()       # 清空new_nodes
                    # current_nodes.append(new_nodes.popleft())
    


    def proMem(self, target:int, bevl:List[Bevl_Node]):
        '''
        证明第target个bevl结点（即，tree_array中第target个）属于SMT。该接口对用户暴露。

        output:
            wit - 对第target个bevl结点的证明（末尾为第target个bevl结点）
        '''
        wit = []
        self.promem(target, wit, len(self.tree_array)-1)

        # 将第target个bevl结点加入witness末尾
        wit.append(bevl[target])
        return wit



    def promem(self, target:int, wit:List[Witness_Node], current_idx:int)->bool:
        '''
        证明第target个叶结点（即，tree_array中第target个）属于SMT。
        递归地计算。对每个结点，若子结点on path from root to target，则该结点也on path，需要加入wit

        input:
            target - 目标结点在BEVL中的索引（同时也是在tree_array中的索引）
            wit - 结点的成员证明，即，一条路径（但没有包含叶结点，为了方便统一处理）
            current_idx - 当前搜索中的结点在tree_array中的索引
        output:
            is_on_path - 当前结点on path
        '''

        # 递归边界：找到target或到达叶结点
        if current_idx == target:
            return True
        if self.tree_array[current_idx].children is None:
            return False

        # 若某个子结点on path，则当前结点也on path
        is_on_path = False
        on_path_pos = -1        # 记录on-path的子结点在所有子结点中的顺序
        for child_idx in self.tree_array[current_idx].children:
            on_path_pos += 1
            if self.promem(target, wit, child_idx):
                is_on_path = True
                break
        
        # 将当前结点加入wit
        if is_on_path:
            children_digest = [self.tree_array[x].dig for x in self.tree_array[current_idx].children]
            wit_node = Witness_Node(children_digest, on_path_pos)
            wit.append(wit_node)
            return True
        else:
            return False
    


    def verMem(wit:List[Witness_Node], root_digest:bytes, key:int):
        '''
        借助SMT验证某个BEVL元素（键为key）的正确性

        input:
        '''

        # 计算target的digest（witness末尾元素即为要证明的bevl元素）
        pre_dig = wit[-1].digest()

        # 从leaf到root地遍历wit中的merkle path，并重新计算根结点摘要
        for i in range(len(wit)-1):
            node = wit[i]
            node.children_digest[node.on_path_pos] = pre_dig
            # 计算当前结点摘要
            msg = b"".join(node.children_digest)
            m = hashlib.sha256()
            m.update(msg)
            pre_dig = m.digest()
        
        # 判断根哈希重建结果是否等于可信第三方存储的root_digest
        assert root_digest == pre_dig
        # 判断被证明的bevl元素的key是否正确
        assert key == wit[-1].key[1]

    

    def proNonmem(self, left_neighbor:int, bevl:List[Bevl_Node]):
        '''
        证明某个键k_q不属于SMT。
        实际计算中，给定k_q的左邻居索引，根据SMT证明左邻居的membership，然后将默克尔证明与右邻居BEVL结点打包作为witness

        input:
            left_neighbor - 左邻居结点在BEVL中的索引（同时也是在tree_array中的索引）。
                            若左邻居为-1，表明要证明的元素小于bevl中所有元素；若左邻居为len(bevl)-1，说明要证明的元素大于bevl中所有
            bevl - BEVL列表
        output:
            wit - 前面的元素为对左邻居bevl结点的默克尔证明；最后两个元素为左、右邻居bevl节点
        '''

        wit = []

        if left_neighbor == -1:     # 特殊情况，需要为右邻居生成证明
            self.promem(left_neighbor + 1, wit, len(self.tree_array)-1)
            wit.append((bevl[left_neighbor+1],))       # 只将右邻居加入
        else:                       # 为左邻居生成默克尔证明
            self.promem(left_neighbor, wit, len(self.tree_array)-1)
            if left_neighbor == len(bevl)-1:        # 特殊情况，只为左邻居生成证明
                wit.append((bevl[left_neighbor],))       
            else:                                   # 为左、右邻居生成证明
                wit.append((bevl[left_neighbor], bevl[left_neighbor+1]))       

        return wit



    def verNonmem(wit:List[Witness_Node], root_digest:bytes, key:Tuple[int, int]):
        '''
        借助SMT验证键key的NonMembership

        input:
        '''

        # 验证默克尔证明
        # 特殊情况1：要证明的元素比bevl中所有元素都小。此时要验证右邻居确实是列表开头
        if len(wit[-1]) == 1 and wit[-1][0].key > key:
            for i in range(len(wit)-1):
                assert wit[i].on_path_pos == 0
        # 特殊情况2：要证明的元素比bevl中所有元素都大。此时要验证左邻居确实是列表最后一个
        elif len(wit[-1]) == 1 and wit[-1][0].key < key:
            assert wit[-1][0].ptr == bytes(32)
        
        pre_dig = wit[-1][0].digest()           # 左/右邻居的digest

        # 从leaf到root地遍历wit中的merkle path，并重新计算根结点摘要
        for i in range(len(wit)-1):
            node = wit[i]
            node.children_digest[node.on_path_pos] = pre_dig
            # 计算当前结点摘要
            msg = b"".join(node.children_digest)
            m = hashlib.sha256()
            m.update(msg)
            pre_dig = m.digest()
        
        # 判断根哈希重建结果是否等于可信第三方存储的root_digest
        assert root_digest == pre_dig

        # 对于一般情况：
        if len(wit[-1]) == 2:
            # 判断根据左邻居中的哈希指针，验证右邻居结点的正确性
            assert wit[-1][0].ptr == wit[-1][1].digest()            
            # 判断key确实不存在，即 左邻居的key < key < 右邻居的key
            assert wit[-1][0].key < key and key < wit[-1][1].key

        







