import owner
import server
import user
from Graph import Graph, Node
from web3 import Web3
import json
import copy
from itertools import combinations



ganache_url = "ws://127.0.0.1:8545"
web3 = Web3(Web3.WebsocketProvider(ganache_url, websocket_kwargs={'timeout': 360}))
contract_address='0xC1910bBBd3fed63dFB0697Df6e987067bB270C73'
json_file='../basic/contract/build/contracts/ADS.json'
abi=None
with open(json_file,'r') as f:
    contract_json =json.load(f)
    abi=contract_json['abi']
contract=web3.eth.contract(address=contract_address,abi=abi)


G = Graph()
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
index, _ = owner.construct(G, web3, contract)

# 查询参数
W_q = ["b", "d", "l"]

# 服务器查询
VO = server.query(G, index, copy.deepcopy(W_q))
# for x in VO:
#     for y in x:
#         print(y)


# 用户验证
candidate_roots = user.verify(VO, W_q, web3, contract)
# print(candidate_roots)



W_set = ["a", "b", "c", "d", "e", "f", "g", "h", "l"]
for k in range(2, len(W_set)+1):
    combos = list(combinations(W_set, k))       # 长度为k的所有组合
    for x in combos:
        W_q = list(x)
        # print(W_q)
        VO = server.query(G, index, copy.deepcopy(W_q))
        candidate_roots = user.verify(VO, W_q, web3, contract)
        assert set(server.get_correct_results(W_q, index)) == set(candidate_roots)
print("所有测试点通过")