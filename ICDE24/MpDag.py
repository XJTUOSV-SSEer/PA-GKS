from typing import *
import Graph
import hashlib
import struct



class mpdag_node:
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




