import owner
import server
import user
from Graph import Graph, Node
from web3 import Web3
import json
import copy
from typing import *
import random
import os
import re
import pickle
import pandas as pd
from collections import defaultdict
import spacy


# pip install spacy=3.6 pandas tqdm
# 从https://github.com/explosion/spacy-models/releases?q=en_core_web_sm&expanded=true
# 手动下载en_core_web_sm-3.6.0.tar.gz: 
# https://github.com/explosion/spacy-models/archive/refs/tags/en_core_web_sm-3.6.0.tar.gz
# 然后编译：pip install en_core_web_sm-3.6.0.tar.gz



def construct_graph_from_dblp(file_path:str, output_path, threshold:int)->Graph:
    '''
    根据DBLP数据集，构造有向图，图对象持久化存储。图中有两种顶点：作者/论文。
    作者顶点中，关键字集合为姓名单词；论文定点中，关键字集合为题目单词、刊物名称
    (i) 若论文A引用论文B，生成一条从顶点A->顶点B的边；
    (ii) 若C为论文A的作者，生成一条顶点C->顶点A的边；
    (iii) 任意一对合作者之间有双向的边
    input:
        file_path - 数据集相对路径
        threshold - 结点数上限
    output:

    '''

    # 加载英文模型用于识别关键字
    nlp = spacy.load("en_core_web_sm")

    # 读取数据集
    with open(file_path, 'r', encoding='utf-8') as file:
        dataset:Dict[str, Dict] = json.load(file)
    
    G = Graph()
    # 边权的上/下界
    lb = 1
    ub = 1

    # 将论文的key与作者姓名统一编码为一个正整数作为顶点的id，如128900
    # 使用一个字典维护
    id_map:Dict[str, int] = {}
    id_counter = 1


    # 'conf/popl/Cooper82'

    # 遍历所有论文元素
    for key, paper in dataset.items():
        # 判断此论文是否包含cite字段。若包含，生成指向引文的边
        if 'cite' in paper:
            # 对此论文构造顶点
            if key not in id_map:
                id_map[key] = id_counter
                id_counter += 1
                G.add_node(Node(id_map[key], extract_keywords(paper['title'][0], nlp)))

            cited_papers = paper['cite']
            for _key in cited_papers:
                if _key != "..." and _key in dataset:
                    if _key not in id_map:
                        id_map[_key] = id_counter
                        id_counter += 1
                        G.add_node(Node(id_map[_key], extract_keywords(dataset[_key]['title'][0], nlp)))
                    # 增加边。随机生成边权
                    G.add_edge(id_map[key], id_map[_key], random.uniform(lb, ub))
    
    
    # 储存论文的键
    keys = list(id_map.keys())
    # 储存keys对应论文中的作者
    author_set = set()
    for key in keys:
        paper = dataset[key]
        if 'author' not in paper:
            continue

        # 将文章中的前三作者加入author_set
        author_set.update(paper['author'][0:3])
        
        # 构造作者结点以及相应的边
        for at in paper['author']:
            if at not in id_map:
                # 构造作者顶点，只包含first name
                id_map[at] = id_counter
                id_counter += 1
                G.add_node(Node(id_map[at], set([re.split(r'[;,\s.]+', at)[0]])))
            # 将作者顶点链接到论文顶点
            G.add_edge(id_map[at], id_map[key], 1)

        # 构造作者间的合作关系
        if len(paper['author']) > 1:
            for at1 in paper['author']:
                for at2 in paper['author']:
                    random_number1 = random.randint(1, 10)
                    random_number2 = random.randint(1, 10)
                    if at1 != at2 and random_number1 <= 10:
                        G.add_edge(id_map[at1], id_map[at2], random.uniform(lb, ub))                       
                    if at1 != at2 and random_number2 <= 10:
                        G.add_edge(id_map[at2], id_map[at1], random.uniform(lb, ub))
    
    print("stage 1")

    # 以上是对有引用/被引用的论文的处理。接下来，从其余论文中寻找一定数量的论文并将其加入图。
    # 为了使得图更为连通，若一个论文的作者已在图中，那么优先将其加入（弃用）
    i = int(G.count_nodes() / 10000)        # 记录已生成node数量
    for key, paper in dataset.items():
        if G.count_nodes() > threshold:
            break
        if key in keys:
            continue
        if 'author' not in paper:
            continue

        if int(G.count_nodes() / 10000) > i:
            i = int(G.count_nodes() / 10000)
            print("node数:", G.count_nodes())
            print("edge数:", G.count_edges())
            print("keywords数:", len(G.keywords))
        
        # 判断论文中的作者是否已存在于图中（前3作者）
        list_set = set(paper['author'][0:3])
        # intersection = list_set & G.nodes.keys()        # 取交集
        # if bool(intersection):
        if True:
            # 为此论文构造顶点
            if key not in id_map:
                id_map[key] = id_counter
                id_counter += 1
                G.add_node(Node(id_map[key], extract_keywords(paper['title'][0], nlp)))
            
            for at in list_set:
                # 将新的作者加入图
                if at not in id_map:
                    id_map[at] = id_counter
                    id_counter += 1
                    G.add_node(Node(id_map[at], set([re.split(r'[;,\s.]+', at)[0]])))
                # 将作者顶点链接到论文顶点
                G.add_edge(id_map[at], id_map[key], 1)
            
            # 构造作者间的合作关系（使用骰子模型，控制生成边的数量）
            if len(list_set) > 1:
                for at1 in list_set:
                    for at2 in list_set:
                        random_number1 = random.randint(1, 10)
                        if at1 != at2 and random_number1 <= 4:
                            G.add_edge(id_map[at1], id_map[at2], random.uniform(lb, ub))
                        random_number2 = random.randint(1, 10)
                        if at1 != at2 and random_number2 <= 4:
                            G.add_edge(id_map[at2], id_map[at1], random.uniform(lb, ub))

    # 使用pickle持久化存储图G
    with open(output_path, 'wb') as f:
        pickle.dump(G, f)

    return G


    

def extract_keywords(text:str, nlp, top_n=5, min_word_length=3)->Set[str]:
    '''
    使用NLP技术，从文本中提取关键字，并统一转换为小写
    NLP模型为en_core_web_sm-3.6.0

    input:
        text - 文本
        top_n - 返回关键词数量
        min_word_length - 关键词最小长度
    '''

    # 处理文本
    doc = nlp(text)
    # 定义要排除的通用词
    excluded_words = {
        'paper', 'study', 'research', 'approach', 'method', 
        'model', 'system', 'analysis', 'using', 'based',
        'novel', 'new', 'toward', 'towards', 'via', 'result',
        'show', 'find', 'investigate', 'examine', 'propose',
        'develop', 'present', 'include', 'discuss', 'describe',
        'consider', 'suggest', 'indicate', 'demonstrate'
    }

    # 排除的词性标签
    excluded_pos = {'DET', 'ADP', 'CONJ', 'CCONJ', 'PART', 'AUX', 'PRON'}

    # 提取名词、形容词、动词作为关键词
    # 筛选条件：
        # 1. 是名词/专有名词/形容词
        # 2. 不是停用词
        # 3. 不是标点符号
        # 4. 长度满足要求
        # 5. 不在排除列表中
    keywords = []
    for token in doc:
        # 筛选名词、专有名词和形容词
        if (token.pos_ in {'NOUN', 'VERB', 'PROPN'}) and \
           not token.is_punct and \
           len(token.text) >= min_word_length and \
           token.lemma_.lower() not in excluded_words:    
            keywords.append(token.lemma_.lower())           # lemma_为单词的还原形式，小写
    
    # 根据词频对keywords排序
    keyword_counts = Counter(keywords)
    
    # 按频率排序，频率相同则按首次出现位置排序
    sorted_keywords = sorted(
        keyword_counts.items(),
        key=lambda x: (-x[1], text.lower().find(x[0]))
    )
    
    # 返回top_n个关键词
    return [kw[0] for kw in sorted_keywords[:top_n]]


def sort_by_len_of_kwlist(file_path:str, w=None):
    '''
    对图数据中指定关键字w构造KN LIST，计算list长度，并根据list长度排序
    '''
    # 读取对象
    with open(file_path, 'rb') as f:
        G = pickle.load(f)
    
    keywords = []
    if w is None:
        keywords = G.keywords.keys()
    else:
        keywords = [w]
        
    s = {}
    for w in keywords:
        l = owner.construct_kn(G, w)
        s[w] = len(l)
        print(w, len(l))
        # print(l)
        with open('./knlist.txt', 'w') as f:
            for t in l:
                f.write(f"{t}\n")
    # # 排序
    # sorted_items = sorted(s.items(), key=lambda x: -x[1])
    # # 排序结果写入文件
    # with open('../dataset/dblp_kwlist_len.txt', 'w') as f:
    #     for key, value in sorted_items:
    #         f.write(f"{key}: {value}\n")  # 写入 "key: value" 格式



def get_subgraph(G:Graph, num_of_nodes:int)->Graph:
    '''
    从图中截取一定的子图。具体地，修改对象中的keywords, nodes, adj成员
    input:
        num_of_nodes - 子图中的顶点数
    '''
    # 子图中的三个成员变量
    _nodes = {}
    _keywords = {}
    _adj = {}
    
    # 从G.nodes中随机选取num_of_nodes个顶点，并构造新字典
    subgraph_nodes = set(random.sample(list(G.nodes.keys()), num_of_nodes))
    _nodes = {k: G.nodes[k] for k in subgraph_nodes}

    # 根据子图中的顶点构造子图的_keywords与_adj
    _keywords = {
        k: v & subgraph_nodes  # 取 v 和 subgraph_nodes 的交集
        for k, v in G.keywords.items()
        if v & subgraph_nodes  # 可选：如果交集为空，则不保留该键
    }

    for nd in _nodes:
        if nd in G.adj:
            dic = G.adj[nd]
            _dic = {k:v for k, v in dic.items() if k in _nodes}
            _adj[nd] = _dic
    
    subgraph = Graph()
    subgraph.nodes = _nodes
    subgraph.keywords = _keywords
    subgraph.adj = _adj
    return subgraph


# # 根据DBLP数据集构造图并持久化存储
# if __name__ == "__main__":
#     file_path = "../dataset/DBLP/dblp_processed.json"
#     output_path = "../dataset/DBLP/dblp.pkl"
#     G = construct_graph_from_dblp(file_path, output_path, 500000)
#     print(G.count_nodes())
#     print(G.count_edges())
#     print(len(G.keywords))

# DBLP图数据: 510001 nodes, 1252886 edges, 74142 keywords


# # 根据已有的图构造子图
# if __name__ == "__main__":
#     file_path = "../dataset/DBLP/dblp.pkl"
#     with open(file_path, 'rb') as f:
#         G = pickle.load(f)
#     for nodes_of_subgraph in range(50000, 260000, 50000):
#         _G = get_subgraph(G, nodes_of_subgraph)
#         print(_G.count_nodes())
#         print(_G.count_edges())
#         #  将子图写入文件
#         output_path = "../dataset/DBLP/dblp" + str(nodes_of_subgraph) + ".pkl"
#         with open(output_path, 'wb') as f:
#             pickle.dump(_G, f)

# # 输出关键字的KN LIST长度
# if __name__ == "__main__":
#     file_path = "../dataset/DBLP/dblp.pkl"
#     sort_by_len_of_kwlist(file_path)







def construct_graph_from_imdb(name_path:str, title_path:str, principal_path:str, 
                                    output_path:str, threshold:int)->Graph:
    '''
    根据IMDB数据集，构造有向图，图对象持久化存储。图中有2种顶点：电影/参与者（导演/演员）。
    电影与人都有唯一的标识符
    电影顶点中，关键字集合为标题的各个单词；参与者顶点中，关键字集合为人名的各个单词
    (i) 若参与者A参与电影B，生成一条顶点A->顶点B的边；
    (ii) 电影的任意合作者之间有双向边
    input:
        file_path - 数据集相对路径
        threshold - 结点数上限
    output:

    '''
    # 读取数据集
    with open(name_path, 'r', encoding='utf-8') as file:
        dataset_name:Dict[str, str] = json.load(file)
    with open(title_path, 'r', encoding='utf-8') as file:
        dataset_title:Dict[str, str] = json.load(file)

    # 将电影和参与者的编号统一编码为一个正整数作为顶点的id，如128900
    # 使用一个字典维护
    id_map:Dict[str, int] = {}
    id_counter = 1

    # 加载英文模型用于识别关键字
    nlp = spacy.load("en_core_web_sm")
    
    # 提取每部电影的参与者
    dataset_principals = process_principals(principal_path, dataset_name, dataset_title)

    # 遍历电影，构造图。
    G = Graph()
    lb = 1
    ub = 1
    for tconst, participants in dataset_principals.items():
        # print(len(participants))
        # 判断是否已构造足够多的顶点
        if G.count_nodes() >= threshold:
            break

        # if G.count_nodes() % 1000 == 0:
        #     print(G.count_nodes())

        if tconst not in dataset_title:
            continue

        # 构造电影对应的顶点
        if tconst not in id_map:
            id_map[tconst] = id_counter
            id_counter += 1
            G.add_node(Node(id_map[tconst], extract_keywords(dataset_title[tconst], nlp)))      # 用NLP提取题目中的关键词

        # print(f"title：{dataset_title[tconst]}")
        # print(f"关键字:{extract_keywords(dataset_title[tconst], nlp)}")

        # 遍历参与者
        for nconst in participants:
            if nconst not in dataset_name:
                continue

            # print(f"演员：{dataset_name[nconst]}")
            # print(f"关键字:", re.findall(r"\b[\w'-]+\b", dataset_name[nconst]))

            # 构造参与者对应的顶点
            if nconst not in id_map:
                # if id_map[nconst] not in G.nodes:
                id_map[nconst] = id_counter
                id_counter += 1
                G.add_node(Node(id_map[nconst], {word.lower() for word in re.findall(r"\b[\w'-]+\b", dataset_name[nconst])}))
            
            # 构造参与者与电影间的边
            G.add_edge(id_map[nconst], id_map[tconst], 1)

        # 构造参与者之间的边（这里控制边的数量，使用随机数判断是否生成边）
        for nc1 in participants:
            for nc2 in participants:
                if nc1 in dataset_name and nc2 in dataset_name and nc1 != nc2:
                    random_number = random.randint(1, 12)
                    if random_number <= 1:
                        G.add_edge(id_map[nc1], id_map[nc2], random.uniform(lb, ub))
                    # if random_number > 5:
                    #     G.add_edge(id_map[nc2], id_map[nc1], random.uniform(lb, ub))
    
    # 使用pickle持久化存储图G
    with open(output_path, 'wb') as f:
        pickle.dump(G, f)
    
    return G





def process_principals(file_path, dataset_name, dataset_title):
    """
    提取每部电影的演员和导演
    
    返回:
        dict: {
            tconst: [nconst1, nconst2...]
        }
    """
    # 读取整个文件（不进行内存优化）
    df = pd.read_csv(
        file_path,
        sep='\t',
        usecols=['tconst', 'nconst', 'category'],
        dtype={'tconst': str, 'nconst': str, 'category': str}
    )
    
    # 初始化结果字典
    result = {}
    
    # 找到前ub个电影（全部遍历数据量太大，构造图用不着这么多数据）
    ub = 200000
    for _, row in df.iterrows():
        if len(result) > ub:
            break

        tconst = row['tconst']
        category = row['category']
        nconst = row['nconst']
        
        # 初始化该电影的记录（如果尚未存在）
        if tconst not in result:
            result[tconst] = set()
        
        # 根据类别添加到相应集合
        if category in ['actor', 'actress', 'directors']:
            result[tconst].add(nconst)
    
    print("电影数:", len(result))

    return result


# # 根据IMDB数据集构造图并持久化存储
# if __name__ == "__main__":
#     name_path = "../dataset/IMDB/name.json"
#     title_path = "../dataset/IMDB/title.json"
#     principal_path = "../dataset/IMDB/title.principals.tsv"
#     output_path = "../dataset/IMDB/imdb.pkl"
#     G = construct_graph_from_imdb(name_path, title_path, principal_path, output_path, 500000)
#     print(G.count_nodes())
#     print(G.count_edges())
#     print(len(G.keywords))

# 282410 nodes, 1482309 edges, 18139 keywords


# 根据已有的图构造子图
if __name__ == "__main__":
    file_path = "../dataset/IMDB/imdb.pkl"
    with open(file_path, 'rb') as f:
        G = pickle.load(f)

        nodes_of_subgraph = 205000
        _G = get_subgraph(G, nodes_of_subgraph)
        print(_G.count_nodes())
        print(_G.count_edges())
        output_path = "../dataset/IMDB/imdb" + str(nodes_of_subgraph) + ".pkl"
        with open(output_path, 'wb') as f:
            pickle.dump(_G, f)


    # for nodes_of_subgraph in range(50000, 100000, 250000):
    #     _G = get_subgraph(G, nodes_of_subgraph)
    #     print(_G.count_nodes())
    #     print(_G.count_edges())
    #     #  将子图写入文件
    #     output_path = "../dataset/DBLP/dblp" + str(nodes_of_subgraph) + ".pkl"
    #     with open(output_path, 'wb') as f:
    #         pickle.dump(_G, f)
