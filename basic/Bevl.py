import hashlib
from typing import *



class Bevl_Node:
    '''
    backward expanded vertices list中的结点
    '''

    # key:int - 顶点id
    # ptr:bytes - 哈希指针
    def __init__(self, key:int) -> None:
        self.key:int = key
        self.ptr:bytes = None
    
    def digest(self)->bytes:
        '''
        返回结点的哈希值，定义为 H(key||ptr)
        '''
        m = hashlib.sha256()
        msg = str(self.key)
        m.update(msg.encode() + self.ptr)
        return m.digest()
    
    



