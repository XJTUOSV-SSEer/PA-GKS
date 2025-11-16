import hashlib
from typing import *
import struct



class Bevl_Node:
    '''
    backward expanded vertices list中的结点
    '''

    # key:Tuple[int, int] - 复合键(tier, 顶点id)
    # dist:float - 顶点到关键字的最短距离
    # ptr:bytes - 哈希指针
    def __init__(self, key:Tuple[int, int], dist:float) -> None:
        self.key:Tuple[int, int] = key
        self.dist = dist
        self.ptr:bytes = None
    
    def digest(self)->bytes:
        '''
        返回结点的哈希值，定义为 H(key||dist||ptr)
        '''
        m = hashlib.sha256()
        msg = str(self.key[0]) + str(self.key[1])
        
        m.update(msg.encode() + struct.pack('d', self.dist) + self.ptr)
        return m.digest()



