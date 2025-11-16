import xml.sax
from collections import defaultdict
import json
import os

class DBLPHandler(xml.sax.ContentHandler):
    """SAX处理器类，用于提取article和inproceedings元素"""
    def __init__(self):
        super().__init__()
        self.records = {}          # 最终输出字典 {key: {field: [values]}}
        self.current_key = None    # 当前处理的元素key
        self.current_record = None # 当前元素的字段字典
        self.current_field = None  # 当前处理的字段名
        self.current_content = []  # 当前字段的内容缓存

    def startElement(self, name, attrs):
        """元素开始事件处理"""
        # 只处理article和inproceedings元素
        if name in ['article', 'inproceedings']:
            self.current_key = attrs.get('key')
            if self.current_key:
                self.current_record = defaultdict(list)
            else:
                print(f"警告: 忽略无key的{name}元素")
        
        # 处理目标字段（包括author、cite等）
        elif self.current_record is not None and name in ['author', 'cite', 'title', 'year', 'pages', 'journal', 'booktitle']:
            self.current_field = name
            self.current_content = []

    def characters(self, content):
        """文本内容事件处理"""
        if self.current_field and content.strip():
            self.current_content.append(content.strip())

    def endElement(self, name):
        """元素结束事件处理"""
        # 元素结束，保存结果
        if name in ['article', 'inproceedings']:
            if self.current_key and self.current_record:
                self.records[self.current_key] = dict(self.current_record)
            self._reset_state()
        
        # 字段结束，保存内容（忽略值为"..."的cite）
        elif self.current_field == name:
            content = ''.join(self.current_content)
            if content and not (name == 'cite' and content == '...'):
                self.current_record[name].append(content)
            self.current_field = None
            self.current_content = []

    def _reset_state(self):
        """重置解析状态"""
        self.current_key = None
        self.current_record = None
        self.current_field = None
        self.current_content = []

def parse_dblp(xml_path):
    """解析XML文件并返回处理后的字典"""
    handler = DBLPHandler()
    parser = xml.sax.make_parser()
    parser.setFeature(xml.sax.handler.feature_namespaces, 0)
    parser.setContentHandler(handler)
    parser.parse(xml_path)
    return handler.records

def save_to_json(data, output_path):
    """将字典保存为JSON文件"""
    os.makedirs(os.path.dirname(output_path) or '.', exist_ok=True)
    with open(output_path, 'w', encoding='utf-8') as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
    print(f"已保存 {len(data)} 条记录到 {output_path}")

if __name__ == '__main__':
    # 输入输出配置
    input_xml = 'dblp_fixed.xml'
    output_json = 'dblp_processed.json'
    
    # 解析处理
    print(f"开始解析 {input_xml}...")
    dblp_data = parse_dblp(input_xml)
    
    # 打印示例
    print("\n示例记录（前3条）:")
    for i, (key, record) in enumerate(dblp_data.items()):
        if i >= 3:
            break
        print(f"\nKey: {key}")
        for field, values in record.items():
            print(f"  {field}: {values}")
    
    # 保存结果
    save_to_json(dblp_data, output_json)











############################### 以下代码为将xml文件中的引用字符进行替换，需要提前运行 #########################




# import json
# from lxml import etree
# from collections import defaultdict
# import re

# def parse_entity_defs_from_dtd(dtd_path):
#     """
#     解析 DTD 文件中所有的实体定义，构造 entity_name -> unicode_char 映射
#     例如：<!ENTITY eacute "&#233;"> => {'eacute': 'é'}
#     """
#     entity_map = {}

#     with open(dtd_path, encoding='utf-8') as f:
#         content = f.read()

#     # 匹配 ENTITY 定义：<!ENTITY name "value">
#     entity_defs = re.findall(r'^\s*<!ENTITY\s+(\w+)\s+"(&#\d+;)"\s*>', content, re.MULTILINE)

#     for name, value in entity_defs:
#         # 如果是数值实体，如 &#233;，则转为字符
#         if value.startswith("&#"):
#             codepoint = int(value.strip("&#;"))
#             entity_map[name] = chr(codepoint)
#         else:
#             # 否则是普通字符串
#             entity_map[name] = value

#     return entity_map

# def replace_entities_in_xml(xml_path, entity_map, output_path):
#     """
#     读取 XML 文件并替换其中的 &name; 实体引用为真实字符
#     """
#     with open(xml_path, encoding='utf-8') as f:
#         xml_text = f.read()

#     # 替换所有 &name; 为实际字符
#     def repl(match):
#         name = match.group(1)
#         return entity_map.get(name, match.group(0))  # 保留未识别的实体原样

#     fixed_xml = re.sub(r"&(\w+);", repl, xml_text)

#     with open(output_path, "w", encoding='utf-8') as f:
#         f.write(fixed_xml)

#     print(f"✅ 实体替换完成，新文件已保存为：{output_path}")





# def extract_all_entries(xml_path, output_json_path):
#     """
#     提取 DBLP.xml 中所有类型为 article 或 inproceedings 的元素，并返回列表
    
#     Args:
#         xml_path (str): DBLP.xml 文件路径
        
#     Returns:
#         list: 包含所有 article 和 inproceedings 元素的字典，键为论文的key，值为一个字典表示论文的各项信息
#     """
#     dataset = {}
    
#     # 使用流式解析器（节省内存）
#     parser = etree.XMLParser(load_dtd=True, resolve_entities=True, huge_tree=True)
#     context = etree.iterparse(
#         xml_path, 
#         events=('end',), 
#         tag=('article', 'inproceedings'),
#         resolve_entities=True,
#         huge_tree=True
#     )
    
#     for event, elem in context:
#         entry = {'type': elem.tag}  # 记录元素类型（article/inproceedings）
#         entry['key'] = elem.get('key')  # 获取 key 属性
        
#         # 使用 defaultdict 自动处理多值字段
#         field_values = defaultdict(list)
        
#         # 提取所有子元素内容
#         for child in elem:
#             if child.text and child.text.strip():  # 只处理有实际内容的字段
#                 field_values[child.tag].append(child.text.strip())
        
#         # 处理单值和多值字段
#         for field, values in field_values.items():
#             if field in ['author', 'cite']:
#                 entry[field] = values  # 保持为列表
#             else:
#                 entry[field] = values[0] if len(values) == 1 else values  # 单值时直接存储，多值时存储列表
        
#         dataset[elem.get('key')] = entry
        
#         # 清理内存
#         elem.clear()
#         while elem.getprevious() is not None:
#             del elem.getparent()[0]
    
#     # 写入 JSON 文件
#     with open(output_json_path, 'w', encoding='utf-8') as f:
#         json.dump(dataset, f, ensure_ascii=False, indent=2)
    
#     return dataset






# def extract_entries_with_cite(xml_path, output_json_path):
#     '''
#     将所有包含cite字段的article或inproceedings元素提取为一个entry。之后，再次扫描将所有被引用的元素也加入数据集
#     '''
#     result = []
#     # 论文的key
#     paper_keys = set()

#     # 安全解析器，允许实体加载（依赖于 <!DOCTYPE ...>）
#     parser = etree.XMLParser(load_dtd=True, resolve_entities=True, huge_tree=True)

#     # 使用 iterparse 流式处理，节省内存
#     context = etree.iterparse(xml_path, events=('end',), 
#     tag=('article', 'inproceedings', 'proceedings', 'phdthesis', 'mastersthesis'), resolve_entities=True, huge_tree=True)

#     for event, elem in context:
#         # 是否含有 <cite> 子节点
#         cite_elems = elem.findall('cite')
#         if cite_elems:
#             entry = {'type': elem.tag}
#             entry['key'] = elem.get('key')
#             for child in elem:
#                 if child.text and child.tag != 'cite':
#                     entry[child.tag] = child.text.strip()
#                 elif child.tag == 'cite':
#                     # 过滤掉 "..." 字符串
#                     cite_text = child.text.strip() if child.text else ''
#                     if cite_text != "...":  # 仅保留非 "..." 的引用
#                         entry.setdefault('cite', []).append(cite_text)
#             result.append(entry)
            
#             # print(entry['key'])
    

#         # 清理以节省内存
#         elem.clear()
#         while elem.getprevious() is not None:
#             del elem.getparent()[0]
#     return result

#     # 写入 JSON 文件
#     # with open(output_json_path, 'w', encoding='utf-8') as f:
#     #     json.dump(result, f, ensure_ascii=False, indent=2)








# # === 示例调用 ===
# dtd_file = "dblp.dtd"          # DTD 文件路径
# xml_file = "dblp.xml"          # 原始 XML 文件路径
# output_file = "dblp_fixed.xml" # 替换后输出路径

# # 将xml文件中的字符实体引用替换为字符
# # entity_map = parse_entity_defs_from_dtd(dtd_file)
# # replace_entities_in_xml(xml_file, entity_map, output_file)

# # 获取所有包含引用/被引用的article和inproceedings元素
# # dataset = extract_entries_with_cite(output_file, "output.json")

# # 获取所有article和inproceedings元素
# dataset = extract_all_entries('dblp_fixed.xml', 'dblp.json')


