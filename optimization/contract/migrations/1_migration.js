// require函数的参数为要部署的合约的名称
var MyContract = artifacts.require("ADS");

module.exports = function(deployer) {
  // 部署步骤
  deployer.deploy(MyContract);
};