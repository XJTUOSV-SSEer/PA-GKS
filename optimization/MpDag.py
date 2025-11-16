from typing import *
import Graph
import hashlib
import struct
from collections import OrderedDict
import heapq
import copy




class MpDag_proof:
    '''
    MpDag中对元素的证明，证明包含一条merkle path与一个根结点digest列表。
    '''
    # merkle_path:List[mpdag_node] = None
    # root_digest:List[bytes] = None

    def __init__(self) -> None:
        self.merkle_path:List[MpDag_Node] = []
        self.root_digest:List[bytes] = []
    
    def to_path(self) -> List[int]:
        '''
        从证明中提取出路径
        '''
        return [x.graph_node.id for x in self.merkle_path]
    
    def size(self):
        '''
        一个证明的字节数
        '''
        total_bytes = 0
        total_bytes += len(self.root_digest) * 16
        for nd in self.merkle_path:
            total_bytes = total_bytes + len(nd.children) * 16 + nd.graph_node.__size__() + 4
        
        return total_bytes
    


class MpDag_Node:
    '''
    MP-DAG中的树结点。每个树结点等价于一个图顶点。

    fields:
        pos - 搜索时此树结点被访问的顺序。搜索时，按照图顶点id值的升序来排列并访问各个顶点
        graph_node - 图顶点对象
        dst - 此顶点到关键字的距离
        digest - 此顶点的哈希值。H(pos||H(graph_node)||dst||(children_digest))
        children - 指针数组，储存子结点在列表中的下标
    '''

    # pos:int = None
    # graph_node:Graph.Node = None
    # dst:float = None
    # children: List[int] = None
    # digest:bytes = None

    def __init__(self, nd:Graph.Node, dst:float):
        self.pos:int = -1
        self.graph_node:Graph.Node = nd
        self.dst:float = dst
        self.children: List[int] = []
        self.digest :bytes = None

    def get_digest(self, children_digest:List[bytes])->bytes:
        '''
        计算结点的哈希并返回
        input:
            children_digest - 子结点的digest
        '''
        m = hashlib.sha256()
        msg = struct.pack('>i', self.pos)
        msg += self.graph_node.digest()
        msg += struct.pack('>d', self.dst)
        msg += b''.join(children_digest)

        m.update(msg)
        return m.digest()

    def __str__(self):
        return f"Node: pos={self.pos}, id={self.graph_node.id}, dst={self.dst}, children={self.children}\n"

    def size(self):
        '''
        计算结点的存储开销（以字节为单位）
        '''
        total_bytes = 0
        total_bytes += 28
        total_bytes += 4*len(self.children)
        total_bytes += self.graph_node.__size__()
        
        return total_bytes



class MpDag:
    '''
    一个关键字对应的MP-DAG结构。本质上，是构造带有merkle结构的后向扩展树

    field:
        forest - key为子树根结点对应图顶点的id，value为一个列表用于存储子树。多棵子树构成一个森林
        dig - 根哈希
    '''

    def __init__(self, G:Graph, w:str, expanded_vertices:List[Tuple[int, float]]) -> None:
        '''
        input:
            expanded_vertices - 后向扩展中被访问的顶点以及扩展距离，按扩展距离排序。元素为一个tuple: (vid, dist)。
                                该参数传入时为空列表，需要在后向扩展中填充
        '''

        self.forest:Dict[int, List[MpDag_Node]] = OrderedDict()
        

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

        locaton:Dict[int, Tuple[int, int]] = {}  # 辅助结构，在后向扩展中，记录每个顶点在forset中的位置(root, i)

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
                expanded_vertices.append((u, d))        # 更新expanded_vertices
                # 判断是否为子树的根结点
                if d == .0:
                    # 构造树结点作为root
                    tree_node = MpDag_Node(G.nodes[u], d)
                    self.forest[u] = [tree_node]
                    locaton[u] = (u, 0)         # 更新辅助结构location

                # 对于非根结点，不仅需要构造结点，还需要更新父结点中的children数组
                else:
                    tree_node = MpDag_Node(G.nodes[u], d)
                    root_id, i = locaton[pre[u]]
                    self.forest[root_id].append(tree_node)
                    self.forest[root_id][i].children.append(len(self.forest[root_id])-1)      # 更新父结点的children
                    locaton[u] = (root_id, len(self.forest[root_id])-1)         # 更新辅助结构location           

            ord += 1
        

        # 遍历所有树，填充每个结点的pos字段
        sorted_list = []        # 用于辅助获取每个id在有序序列中的索引
        for _, list_mpdag_node in self.forest.items():
            for nd in list_mpdag_node:
                sorted_list.append(nd.graph_node.id)
        sorted_list = sorted(sorted_list)       # 排序
        idx_id = {}         # 储存每个id在有序序列中的索引
        for i in range(0, len(sorted_list)):
            idx_id[sorted_list[i]] = i
        
        for _, list_mpdag_node in self.forest.items():
            # 填充pos字段
            for i in range(0, len(list_mpdag_node)):
                list_mpdag_node[i].pos = idx_id[list_mpdag_node[i].graph_node.id]


        # 递归地计算树的根哈希
        root_digest:List[bytes] = []        # 各棵树的根哈希
        for root_id, list_mpdag_node in self.forest.items():
            root_digest.append(MpDag.compute_merkle(list_mpdag_node, 0))
        # 将所有根哈希级联求哈希作为对应于此关键字w的digest
        msg = b''.join(root_digest)
        m = hashlib.sha256()
        m.update(msg)
        self.dig = m.digest()





    def compute_merkle(tree:List[MpDag_Node], current_idx:int)->bytes:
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
            children_digest.append(MpDag.compute_merkle(tree, child))
        tree[current_idx].digest = tree[current_idx].get_digest(children_digest)
        return tree[current_idx].digest


    def prove(self, root_id:int, idx:int)->MpDag_proof:
        '''
        根据MP-DAG索引，找到root_id为键的子树中第id个MP-DAG结点，并为其做证明。
        '''
        
        # 递归地构造merkle证明
        merkle_path = []
        MpDag.merkle_prove(self.forest[root_id], 0, idx, merkle_path)

        proof = MpDag_proof()
        proof.merkle_path = merkle_path
        # 构造root_digest，把root_id对应的那个位置置为None
        for r, tree in self.forest.items():
            if r == root_id:
                proof.root_digest.append(None)
            else:
                proof.root_digest.append(tree[0].digest)

        return proof
    

    def merkle_prove(tree: List[MpDag_Node], current_idx:int, target_idx:int, merkle_path:List[MpDag_Node])->bool:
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
            if MpDag.merkle_prove(tree, child, target_idx, merkle_path):
                nd:MpDag_Node = copy.deepcopy(tree[current_idx])
                nd.children = [tree[c].digest for c in tree[current_idx].children]
                nd.children[i] = len(merkle_path) - 1
                merkle_path.append(nd)
                return True

        return False
    


    def verify_proof(pi:MpDag_proof, id:int, digest_w:bytes):
        '''
        对单个证明做验证。
        首先验证merkle proof，保证merkle证明是针对id的。由于是单条路径，因此无需递归求解，直接遍历列表即可
        然后，通过与链上的digest_w对比，确保merkle_path的根哈希是正确的

        input:
            可信方维护的digest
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