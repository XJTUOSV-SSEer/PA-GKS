from ast import keyword
from typing import Dict, Optional, Set, Tuple, Any, List
import hashlib


class Node:
    '''
    图结点类。
    fields:
        id - 结点id，一个正整数
        keywords - 结点包含的关键字，一个列表
    '''
    # id : int = None
    # keywords : List[str] = None

    def __init__(self, node_id:int, keywords:Set[str]):
        self.id: int = node_id
        self.keywords:List[str] = list(keywords) if keywords else []
        # self.neighbors = set()
    

    def digest(self) -> bytes:
        '''
        结点的digest。
        '''
        m = hashlib.sha256()
        msg = str(self.id)
        for w in self.keywords:
            msg += w
        m.update(msg.encode())
        return m.digest()
    

    def __size__(self):
        '''
        计算图顶点的存储空间

        output:
            存储空间，单位为字节
        '''
        total_size = 0
        total_size += 4     # id
        for w in self.keywords:
            total_size += len(w)
        return total_size


        




    # def add_keyword(self, keyword):
        # self.keywords.add(keyword)

    # def add_neighbor(self, neighbor_id):
        # self.neighbors.add(neighbor_id)

    def __repr__(self):
        return f"Node(id={self.id}, keywords={self.keywords}, neighbors={self.neighbors})"


class Graph:
    '''
    以邻接表的形式储存图。注意，这里邻接表储存的是图的前驱结点而非后继结点。
    '''

    # 一个映射表，储存w->包含w的结点的id
    # keywords : Dict[str, Set[int]] = None
    # 结点id到实际结点的映射
    # nodes : Dict[int, Node] = None
    # 邻接表，存储前驱结点，key为node_id, value为一个字典，储存前驱node的id与边权重
    # adj : Dict[int, Dict[int,float]] = None


    def __init__(self):
        self.keywords: Dict[str, Set[int]] = {}
        self.nodes: Dict[int, Node] = {}  # key: node_id, value: Node object
        self.adj : Dict[int, Dict[int,float]] = {}

    def add_node(self, node:Node):
        '''
        将一个结点加入图中
        '''
        if node.id not in self.nodes:
            self.nodes[node.id] = node
        
        for w in node.keywords:
            if w not in self.keywords:
                self.keywords[w] = set()
            self.keywords[w].add(node.id)
        

    def add_edge(self, from_id:int, to_id:int, weight:float):
        '''
        将一条边加入图中
        '''
        if to_id not in self.adj:
            self.adj[to_id] = dict()
        self.adj[to_id][from_id] = weight
    
    def count_nodes(self):
        '''
        返回顶点数量
        '''
        return len(self.nodes)

    def count_edges(self):
        '''
        返回边数量
        '''
        count = 0
        for v, edges in self.adj.items():
            count += len(edges)
        return count
        

    # def get_node(self, id):
    #     return self.nodes.get(id)

    # def display(self):
    #     for node in self.nodes.values():
    #         print(node)





# 示例用法
# if __name__ == "__main__":
#     g = Graph()
#     g.add_node(1, ["AI", "ML"])
#     g.add_node(2, ["Blockchain", "Security"])
#     g.add_node(3, ["Database", "Security"])

#     g.add_edge(1, 2)
#     g.add_edge(2, 3)

#     g.display()
