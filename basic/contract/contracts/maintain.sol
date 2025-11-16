pragma solidity >=0.4.22 <0.6.0;
pragma experimental ABIEncoderV2;

contract ADS {
    // 定义存储ACC_w的 mapping
    mapping(string => bytes32) public ACC;

    // 批量设置k-v pair加入ACC
    // _k_list储存若干k，_v_list储存若干value，且元素的顺序与_k_list一致。
    // batch_size为当前批次的元素数量
    function batch_setADS(string[] memory _k_list,bytes32[] memory _v_list,uint batch_size) public{
        for(uint i=0;i<batch_size;i++){
            string memory _key=_k_list[i];
            bytes32 _value=_v_list[i];
            ACC[_key] = _value;
        }
    }


    // 批量获取ACC_w。key为w的列表
    function batch_get_ADS(string[] memory _key_list, uint len) public view returns (bytes32[] memory){
        bytes32[] memory acc_list = new bytes32[](len);

        for(uint i=0; i<len; i++){
            string memory k = _key_list[i];
            acc_list[i] = ACC[k];
        }

        return acc_list;
    }
}