import random
import owner
import server
import user
from Graph import Graph, Node
from web3 import Web3
import os
import re
import pickle
import SMT
from typing import *
import time
import math
import json
from pygm import SortedList
from multiprocessing import Pool, cpu_count

def connect_to_eth(contract_address:str):
    '''
    构造智能合约对象与web3对象
    input:
        contract_address - 合约地址
    output:
        web3 - Web3对象
        contract - 合约对象
    '''
    # ganache网络
    ganache_url = "ws://127.0.0.1:8545"
    web3 = Web3(Web3.WebsocketProvider(ganache_url, websocket_kwargs={'timeout': 7200}))
    json_file='./contract/build/contracts/ADS.json'
    abi=None
    with open(json_file,'r') as f:
        contract_json =json.load(f)
        abi=contract_json['abi']
    contract=web3.eth.contract(address=contract_address,abi=abi)

    return web3, contract



def evaluate_index_construction(file_path:str, web3:Web3, contract):
    '''
    测量索引构造的开销，包括计算/存储/gas开销
    input:
        file_path - 图数据集文件（一个持久化对象）路径
        W_q - 查询的关键字集合
        k - top-k参数
        web3 - Web3对象
        contract - 合约对象
    output:
        gas - acc上链消耗的gas
        time_construct - DO构造索引消耗的时间，以秒为单位
        size_ADS - 图数据库开销，包括索引（即完备集）与实际顶点数据，以MB为单位
    '''

    # 读取数据集获取图
    with open(file_path, 'rb') as f:
        G:Graph = pickle.load(f)

    # DO构造索引
    cpl, gas = owner.construct_for_test(G, web3, contract)

    print(f"acc上链消耗gas: {gas}")

    # 计算数据库的完备集索引存储开销。
    total_bytes = 0     # 字节数
    for _, l in cpl.items():
        for tup in l:
            # 元组为(u)
            if len(tup) == 1:
                total_bytes += len(tup[0])

            # 元组为(u, ord, dist)
            if len(tup) == 3:
                total_bytes += len(tup[0])
                total_bytes += 8

            # 元组为(u, ord, dist, pt, dig)
            if len(tup) == 5:
                total_bytes += len(tup[0])
                total_bytes += 8
                for s in tup[3]:
                    total_bytes += len(s)
                total_bytes += len(tup[4])
    
    # 顶点的存储开销
    # for _, nd in G.nodes.items():
    #     for kw in nd.keywords:
    #         total_bytes += len(kw.encode("utf-8"))
    
    # 索引存储开销：
    print(f"数据库存储开销：{total_bytes/(1024*1024):.3f}")
    


def process_partial_keywords(G:Graph, kw_set:Set[str], contract_address:str, epsilon:int, m:int):
    '''
    对部分关键字进行索引构造
    input:
        kw_set - 图中部分关键字
    '''

    web3, contract = connect_to_eth(contract_address)

    # DO构造索引
    total_bytes = owner.construct_for_test(G, web3, contract, epsilon, m, kw_set)
    
    return total_bytes



def process_partial_knlist(G:Graph, kw_set:Set[str]):
    '''
    对一个关键字集合，计算KN-LIST，并返回包含(w, len(KN-LIST))的列表
    '''
    r = []
    for w in kw_set:
        r.append((w, len(owner.backward_expanded(G, w))))
    return r



def workload_balance(file_path: str):
    '''
    对图中每个关键字，计算对应kn-LIST的长度，并降序排序写入文件
    使用多进程加速
    '''
    # 读取数据集
    with open(file_path, 'rb') as f:
        G:Graph = pickle.load(f)

    num_processes = cpu_count()  # 默认使用所有物理核
    keywords:List[str] = list(G.keywords.keys())
    chunk_size = len(keywords) // num_processes
    partials = []

    for i in range(num_processes):
        lb = i*chunk_size
        ub = (i + 1) * chunk_size if i < num_processes - 1 else len(keywords)
        kw_set = set(keywords[lb:ub])
        partials.append(kw_set)

    # len_kn_list = {} 
    # for w in G.keywords:
    #     len_kn_list[w] = len(owner.construct_kn(G, w))
    
    # 多进程并行处理
    with Pool(num_processes) as pool:
        # 每个子进程处理一部分关键字
        results = pool.starmap(
            process_partial_knlist,
            [(G, kw_set) for kw_set in partials]
        )

    len_kn_list = []
    for _r in results:
        len_kn_list.extend(_r)    
    
    # 按值降序排序，返回排序后的键值对列表
    sorted_items = sorted(len_kn_list, key=lambda item: item[1], reverse=True)
    # 将结果写入文件
    with open('../dataset/DBLP/workload.pkl', 'wb') as f:
        pickle.dump([sorted_items], f)


# if __name__ == "__main__":
#     workload_balance('../dataset/DBLP/dblp250000.pkl')

    


def evaluate_index_construction_parallel(file_path: str, contract_address:str, epsilon:int, m:int, num_processes=None):
    """
    使用多进程并发测试索引构建开销
    （单进程下，程序只能使用单核；而对不同关键字的索引构建并不会造成冲突，因此选择多进程）
    input:
        num_processes - 使用的核数
        epsilon - PGM-INDEX误差界
        m - SMT fanout
    """

    # 读取数据集
    with open(file_path, 'rb') as f:
        G:Graph = pickle.load(f)

    if num_processes is None:
        num_processes = cpu_count()  # 默认使用所有物理核
    
    # 拆分数据集，将关键字集合分为 num_processes 份
    # 拆分策略：根据KN-LIST长度，使得每份的工作负载相似
    # 根据KN-LIST长度对w降序排序，并以round-robbin的方式加入每份
    keywords:List[str] = list(G.keywords.keys())
    # chunk_size = len(keywords) // num_processes

    partials = []       # 储存分配到每个核上的关键字集合
    for i in range(num_processes):
        partials.append(set())
    with open("../dataset/DBLP/workload.pkl", "rb") as f:
        workload = pickle.load(f)
    i = 0
    for w, _ in workload[0]:
        if w in G.keywords:
            partials[i].add(w)
            i = (i+1) % num_processes

    # for i in range(num_processes):
    #     lb = i*chunk_size
    #     ub = (i + 1) * chunk_size if i < num_processes - 1 else len(keywords)
    #     kw_set = set(keywords[lb:ub])
    #     partials.append(kw_set)
    
    # 多进程并行处理
    start = time.perf_counter()
    with Pool(num_processes) as pool:
        # 每个子进程处理一部分关键字
        results = pool.starmap(
            process_partial_keywords,
            [(G, kw_set, contract_address, epsilon, m) for kw_set in partials]
        )

    end = time.perf_counter()
    print(f"总耗时: {end - start:.2f} 秒")

    # 合并结果（gas 和存储开销）
    # total_bytes = sum(r[0] for r in results)
    total_bytes = sum(r for r in results)
    # total_gas = sum(r[1] for r in results)

    # print(f"总 gas 消耗: {total_gas}")
    print(f"总存储开销: {total_bytes / (1024 * 1024):.3f} MB")

                

# 测试索引构造开销
# ganache -l 9007199254740991 -a 1
# if __name__ == "__main__":
#     file_path = "../dataset/DBLP/dblp.pkl"
#     contract_address = "0x850636285cA4498Da2aFDFEBb5Ad2336C16b1aC3"           # 合约地址
#     web3, contract = connect_to_eth(contract_address)
#     evaluate_index_construction(file_path, web3, contract)


# # 多进程并行测试索引构建开销
# # 测试前务必使用workload_balance函数对任务进行负载均衡
# if __name__ == "__main__":
#     # file_path = "../dataset/DBLP/dblp50000.pkl"
#     # file_path = "../dataset/DBLP/dblp100000.pkl"
#     # file_path = "../dataset/DBLP/dblp150000.pkl"
#     # file_path = "../dataset/DBLP/dblp200000.pkl"
#     file_path = "../dataset/DBLP/dblp250000.pkl"
#     # file_path = "../dataset/DBLP/dblp500000.pkl"
#     contract_address = "0x8c004d8A173659595dB74BFb5b824845717BA1d2"           # 合约地址
#     # web3, contract = connect_to_eth(contract_address)
#     evaluate_index_construction_parallel(file_path, contract_address, 128, 32)


# if __name__ == "__main__":
#     # 读取数据集
#     file_path = "../dataset/DBLP/dblp.pkl"
#     with open(file_path, 'rb') as f:
#         G:Graph = pickle.load(f)
#     contract_address = "0x850636285cA4498Da2aFDFEBb5Ad2336C16b1aC3"
#     web3, contract = connect_to_eth(contract_address)
#     w_set = {"database"}
#     total_bytes, gas = owner.construct_for_test(G, web3, contract, w_set)
#     print(f"{total_bytes/(1024*1024)}MB")





def evaluate_search(file_path: str, contract_address:str, W_q:List[str], epsilon:float, m:int):
    '''
    测试服务器的查询性能
    input:
        file_path - 数据集文件
        contract_address - 合约地址
        W_q - 被查询的关键字
        k - 参数
    '''

    web3, contract = connect_to_eth(contract_address)
    with open(file_path, 'rb') as f:
        G:Graph = pickle.load(f)
    print("------------------------- 数据读取完毕 --------------------------------")

    # 先针对W_q中的关键字构造索引
    PGM_INDEX, BEVL, Tree, MPDAG_INDEX, gas = owner.construct(G, web3, contract, epsilon, m, W_q)

    for _w, _l in BEVL.items():
        print(f"_w, bevl长度：{len(_l)}")

    print("------------------------- 索引构造完毕 --------------------------------")

    # 查询
    start = time.perf_counter()
    VO, R, w_b = server.search_for_test(W_q, PGM_INDEX, BEVL, Tree, MPDAG_INDEX)
    end = time.perf_counter()
    print(f"服务器查询耗时: {end - start:.4f} 秒")
    print("------------------------- 服务器查询完毕 --------------------------------")

    # 测量response的size，包含VO和R
    response_bytes = 0
    VO_bytes = 0
    R_bytes = 0
    VO_bytes = VO_bytes + len(VO[0][0])*20 + SMT.witness_size(VO[0][1], 1)        # bevl_b, pi_ht的size
    for r in range(1, len(VO)):
        pi_r = VO[r]
        for i in range(1, len(pi_r)):
            wit = pi_r[i]
            if pi_r[0] == 0:
                VO_bytes += SMT.witness_size(wit[1], 0)
            else:
                VO_bytes += SMT.witness_size(wit, 1)
    
    for w in W_q:
        pi_w = R[w]
        for u in pi_w:
            R_bytes += pi_w[u].size()
    
    response_bytes = R_bytes + VO_bytes

    print(f"VO: {VO_bytes/(1024*1024)} MB, R: {R_bytes/(1024*1024)} MB, response: {response_bytes/(1024*1024)} MB")


    # 验证
    start = time.perf_counter()
    user.verify(W_q, w_b, VO, R, MPDAG_INDEX, web3, contract)
    end = time.perf_counter()
    print(f"用户验证耗时: {end - start:.4f} 秒")
    print("------------------------- 用户验证完毕 --------------------------------")


# # 测试DBLP数据集上的查询性能
# if __name__ == "__main__":
#     file_path = "../dataset/DBLP/dblp250000.pkl"
#     contract_address = "0x8c004d8A173659595dB74BFb5b824845717BA1d2"           # 合约地址
#     epsilon = 128
#     m = 32
#     # W_q = ["database", "Michael"]
#     # W_q = ["Jagadish", "optimization"]
#     # W_q = ["Johanna", "software", "algorithm"]
#     # W_q = ["David", "software", "parameter"]
#     # W_q = ["software", "parameter", "setting"]
#     # W_q = ["database", "Dan"]
#     # W_q = ["Alice", "Danil", "query", "processing"]
#     # W_q = ["Raffaela", "Jagadish", "performance", "improvement"]
#     # W_q = ["Divesh", "Jignesh", "confidentiality", "performance", "encryption"]

#     # W_q = ["database", "Michael"]
#     # W_q = ["performance", "Michael", "Johanna"]
#     # W_q = ["database", "Michael", "Johanna", "software"]
#     # W_q = ["database", "Michael", "Johanna", "software", "performance"]
#     W_q = ["database", "Michael", "Johanna", "software", "performance", "query"]
#     evaluate_search(file_path, contract_address, W_q, epsilon, m)



# 测试IMDB数据集上的查询性能
if __name__ == "__main__":
    file_path = "../dataset/IMDB/imdb205000.pkl"
    contract_address = "0x8c004d8A173659595dB74BFb5b824845717BA1d2"           # 合约地址
    epsilon = 128
    m = 32

    # W_q = ["steven", "spielberg"]
    # W_q = ["downey", "iron", "evans"]
    # W_q = ["titanic", "ryan", "django"]
    W_q = ["godfather", "transformer", "ted", "lawrence", "schindler"]
    

    evaluate_search(file_path, contract_address, W_q, epsilon, m)





def evaluate_PGM_storage(bevl_len:int, epsilon:int):
    '''
    测试PGM Index的存储开销

    input:
        bevl_len - BEVL的长度
        epsilon - PGM-INDEX参数
    '''

    # 随机生成序列bevl_len个正整数
    max_value = 100000000  # 正整数的上界
    numbers = random.sample(range(1, max_value + 1), bevl_len)

    # 构造PGM-INDEX
    pgm_index = SortedList(numbers, epsilon=epsilon)

    # 测试存储所需的byte数
    print(pgm_index.stats()['index size'])



# # 测试PGM-INDEX在不同参数下的存储开销
# if __name__ == "__main__":
#     evaluate_PGM_storage(10000, 128)
#     evaluate_PGM_storage(20000, 128)
#     evaluate_PGM_storage(30000, 128)
#     evaluate_PGM_storage(40000, 128)
#     evaluate_PGM_storage(50000, 128)

#     evaluate_PGM_storage(50000, 8)
#     evaluate_PGM_storage(50000, 16)
#     evaluate_PGM_storage(50000, 32)
#     evaluate_PGM_storage(50000, 64)
#     evaluate_PGM_storage(50000, 128)





def binary_search(arr, lb:int, ub:int, target):
    """
    在有序数组arr的[lb, ub]范围内进行二分搜索，查找目标值target
    
    参数:
        arr: 已排序的列表
        lb: 搜索范围的下界索引
        ub: 搜索范围的上界索引
        target: 要查找的目标值
        
    返回:
        如果找到目标值，返回其索引
        如果未找到，返回-1
    """
    while lb <= ub:
        mid = lb + (ub - lb) // 2  # 防止溢出，等同于(lb + ub)//2
        
        if arr[mid] == target:
            return mid  # 找到目标，返回索引
        elif arr[mid] < target:
            lb = mid + 1  # 目标在右半部分
        else:
            ub = mid - 1  # 目标在左半部分
    
    return -1  # 未找到目标




def evaluate_PGM_search(bevl_len:int, epsilon:int, len_W_q:int):
    '''
    估算当基准bevl长度为bevl_len情况下，相比二分搜索，PGM_index带来的性能提升。
    为了贴合实际，考虑磁盘I/O情况。
    具体地，规定二分搜索中每一次判断需要读取lb, ub, mid所在的三个磁盘块，即单次判断需要3次I/O；那么一次二分搜索共需要 3*log(bevl_len) 次磁盘I/O
    而PGM-INDEX每次搜索最多读取两个块
    '''

    # 随机生成序列bevl_len个正整数
    max_value = 100000000  # 正整数的上界
    numbers = random.sample(range(1, max_value + 1), bevl_len)
    numbers.sort()

    # 构造PGM-INDEX
    pgm_index = SortedList(numbers, epsilon=epsilon)

    start = time.perf_counter()    
    # 测试PGM-INDEX。具体地，从numbers中随机选取一个target并计算其位置，重复 bevl_len * len_W_q 次
    for i in range(bevl_len * len_W_q):
        target = random.choice(numbers)         # 随机选择一个target
        _, lb, ub = pgm_index.approximate_rank(target)
        binary_search(numbers, lb, ub, target)

        # 模拟磁盘I/O：两次I/O即可
        block_number = 2
        block_size = 4096
        for j in range(block_number):
            with open("../dataset/DBLP/dblp50000.pkl", 'rb') as f:
                # 读取一个块(磁盘页面)
                data = f.read(block_size)

    end = time.perf_counter()
    t1 = end - start
    print(f"PGM耗时: {t1:.4f} 秒")

    # 测试二分搜索性能。具体地，从numbers中随机选取一个target并二分搜索，重复 bevl_len * len_W_q 次
    start = time.perf_counter()
    for i in range(bevl_len * len_W_q):
        target = random.choice(numbers)         # 随机选择一个target
        binary_search(numbers, 0, len(numbers)-1, target)

        # 模拟此过程磁盘I/O
        block_number = 3 * math.ceil(math.log2(bevl_len))
        block_size = 4096
        # print(block_number)
        for j in range(block_number):
            with open("../dataset/DBLP/dblp50000.pkl", 'rb') as f:
                # 读取一个块(磁盘页面)
                data = f.read(block_size)


    end = time.perf_counter()
    t2 = end - start
    print(f"二分搜索耗时: {t2:.4f} 秒")

    print(f"提升：{t2-t1:.4f}秒")




# if __name__ == "__main__":
#     evaluate_PGM_search(25000, 64, 10)
