# https://datasets.imdbws.com/title.principals.tsv.gz
# https://datasets.imdbws.com/name.basics.tsv.gz
# https://datasets.imdbws.com/title.basics.tsv.gz
import pandas as pd
import os
import json



def save_to_json(data, output_path):
    """将字典保存为JSON文件"""
    os.makedirs(os.path.dirname(output_path) or '.', exist_ok=True)
    with open(output_path, 'w', encoding='utf-8') as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
    print(f"已保存 {len(data)} 条记录到 {output_path}")



def extract_data(name_path, title_path):
    '''
    读取数据集name.basics与title.basics，分别构造以下字典：{nconst->name}, {tconst->title}
    '''

    # 读取数据集name.basics
    # 只读取必要列，指定数据类型减少内存
    df = pd.read_csv(
        name_path,
        sep='\t',
        usecols=['nconst', 'primaryName'],
        dtype={'nconst': 'string', 'primaryName': 'string'},
        na_values=['\\N']
    )
    
    # 处理缺失值（如有）
    df.dropna(subset=['nconst', 'primaryName'], inplace=True)
    
    # 转换为字典，并将字典写入json文件
    dict_name = dict(zip(df['nconst'], df['primaryName']))
    save_to_json(dict_name, "name.json")


    # 读取数据集title.basics
    df = pd.read_csv(
        title_path,
        sep='\t',
        usecols=['tconst', 'primaryTitle'],
        dtype={'tconst': 'string', 'primaryTitle': 'string'},
        na_values=['\\N']
    )
    
    # 过滤无效标题
    df = df[df['primaryTitle'].notna() & df['tconst'].notna()]
    # 转换为字典，并将字典写入json文件
    dict_title = dict(zip(df['tconst'], df['primaryTitle']))
    save_to_json(dict_title, "title.json")



if __name__ == "__main__":
    name_path = "./name.basics.tsv"
    title_path = "./title.basics.tsv"
    extract_data(name_path, title_path)
