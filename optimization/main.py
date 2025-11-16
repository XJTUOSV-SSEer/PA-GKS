import owner
import server
import user
from Graph import Graph, Node
from web3 import Web3
import json
import copy
from itertools import combinations


########################## 连接到区块链网络 #########################
# ganache网络
# ganache_url = "http://127.0.0.1:8545"
# web3 = Web3(Web3.HTTPProvider(ganache_url))
ganache_url = "ws://127.0.0.1:8545"
web3 = Web3(Web3.WebsocketProvider(ganache_url, websocket_kwargs={'timeout': 3600}))
contract_address='0xC1910bBBd3fed63dFB0697Df6e987067bB270C73'
json_file='./contract/build/contracts/ADS.json'
abi=None
with open(json_file,'r') as f:
    contract_json =json.load(f)
    abi=contract_json['abi']
contract=web3.eth.contract(address=contract_address,abi=abi)



# ganache -l 9007199254740991 -a 1


########################## 算法正确性测试 ###################################
G = Graph()

# 小数据集
# dataset_nodes = {1:{"a"}, 2:{"b"}, 3:{"c"}}
# dataset_edges = {(3, 1, 2), (3,2,3)}

# 中等数据集
# 结点
dataset_nodes = {1:{"b", "f"}, 2:{"a"}, 3: {"c", "e"}, 4:{"b","d"}, 5:{"e","g"}, 6:{"g","h"},\
            7:{"e","f"}, 8:{"a","h"}, 9:{"g","l"}, 10:{"e"}, 11:{"d","f"}, 12:{"c","f"},\
            13:{"d","g","h"}, 14:{"h"}}
# 边
dataset_edges = {(13,1,5),(6,1,1),(13,2,7), (6,2,2),(8,2,4),(7,3,1),(11,3,2),\
                (7,4,9),(8,4,3),(4,5,1),(8,5,5), (9,6,14),(6,7,1),(10,7,13),\
                (11,8,1),(12,8,7),(10,9,3),(9,11,9),(14,11,5),(14,12,8),(9,13,3)}


# 构造图
for id, w_set in dataset_nodes.items():
    G.add_node(Node(id, w_set))
for tup in dataset_edges:
    G.add_edge(tup[0], tup[1], tup[2])

# DO构造索引
epsilon = 3
m = 5
PGM_INDEX, BEVL, Tree, MPDAG_INDEX, INTERVAL_BOUNDS, gas = owner.construct(G, web3, contract, epsilon, m)

# 查询参数
W_q = ['d', 'e']


# 服务器查询
tau = 8
VO, R, w_b = server.search(W_q, tau, PGM_INDEX, BEVL, Tree, MPDAG_INDEX, INTERVAL_BOUNDS)

# 用户验证
Roots, subtree = user.verify(W_q, tau, w_b, VO, R, MPDAG_INDEX, INTERVAL_BOUNDS, web3, contract)

# 与正确结果对比
# correct_results = server.get_correct_results(W_q, BEVL)
# print(f"result is {correct_results==Roots}")
# for u in Roots:
#     print(f"result subtree:{subtree[u]}")


# 批量测试
W_set = ["a", "b", "c", "d", "e", "f", "g", "h", "l"]
for tau in range(0, 300):
    for k in range(2, len(W_set)+1):
        combos = list(combinations(W_set, k))       # 长度为k的所有组合
        for x in combos:
            W_q = list(x)
            print(f"当前变量值: W_q={W_q}, tau={tau}")

            VO, R, w_b = server.search(W_q, tau, PGM_INDEX, BEVL, Tree, MPDAG_INDEX, INTERVAL_BOUNDS)

            # 用户验证        
            Roots, subtree = user.verify(W_q, tau, w_b, VO, R, MPDAG_INDEX, INTERVAL_BOUNDS, web3, contract)
            assert set(server.get_correct_results(W_q, BEVL, tau)) == set(Roots)
            
print("测试点全部通过")
