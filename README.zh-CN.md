# Lean Reorg

[English](README.md) · [Lean 项目黄页](https://github.com/shencebebetterme/lean-portfolio) · [Apache-2.0](LICENSE)

一笔交易先在第 3 块发出日志。链重组后，同一笔交易又在第 4 块入链。这时第 3 块的移除通知迟到了。如果按交易哈希删除，就会误删新日志。[这份 Ganache 记录](examples/fork-replay.json)可以重放全过程，并核对**有序日志索引**是否与给定规范链区间的全量重建完全一致。

## 离线验证

使用 Elan 安装 [lean-toolchain](lean-toolchain) 指定的 Lean 4.35.0。默认测试只需要 Lean、Python 3.10+、Bash 和常用 Unix 工具。

```sh
lake build
.lake/build/bin/reorg examples/fork-replay.json
./scripts/check.sh
.lake/build/bin/reorg examples/missing-backfill.json  # 预期退出 1
```

正例恢复三条日志。[漏扫反例](examples/missing-backfill.json)只有两条，输出 `reason=log_mismatch`、`firstDifference=2`（从零计数），预期第 5 块的日志，实际为空。区块链接或规范日志次序错误时输出 `canonical_chain`。诊断信息用十进制。

| 退出码 | 含义 |
| --- | --- |
| 0 | 链区间结构有效，最终日志完全相等 |
| 1 | 链区间不一致或索引不同 |
| 2 | 输入格式、调用方式或读写错误 |

无参数时逐行读写 JSON，返回所有行中最大的退出码。指定尚不存在的文件路径时，单文件检查成功后会输出包含规范化输入和证明的 Lean 源文件。

```sh
dir=$(mktemp -d)
.lake/build/bin/reorg --certificate "$dir/Fork.lean" examples/fork-replay.json
lake env lean "$dir/Fork.lean"
```

Lean 内核用 `decide +kernel` 计算 `check`，再由 `sound` 推得 `consistent`。证书覆盖解码后的区块和操作列表。解析器、文件来源、链 ID 标签及其与原始 JSON 的对应关系仍需信任。默认测试还会篡改回滚高度，确认 Lean 拒绝被修改的证书。

## 记录格式

[Wire.lean](Reorg/Wire.lean) 读取本项目封装的 **Ethereum JSON-RPC 返回对象**。参见[完整样例](examples/fork-replay.json)。整个记录应使用同一条链和相同日志过滤条件。

* `chainId` 为非零十六进制数量。`blocks` 是非空连续区间，包含空块。每块取 `eth_getBlockByNumber` 的 `number`、`hash`、`parentHash`，并附上 `eth_getLogs` 返回的 `logs`。检查父子链接、哈希唯一性、日志所属区块、日志序号严格递增及交易序号非递减。
* 日志字段为 `blockNumber`、`blockHash`、`transactionHash`、`transactionIndex`、`logIndex`、`address`、`topics`、`data` 和布尔值 `removed`。数量使用最短 0x 十六进制表示，最多 256 位。字节串统一转小写，哈希和主题各 32 字节，地址 20 字节。暂不支持待入链日志。忽略区块和日志中的附加字段。
* `events` 按接收顺序排列，每项只有一个键。`{"log": ...}` 根据移除标记按**完整日志**增删。重复添加和删除不存在的日志均无影响。`{"rollback":"0x3"}` 删除第 3 块及之后的所有日志。`{"scan":[...]}` 依次补扫，跳过完全相同的已有记录。规范链和补扫中不允许已移除日志。
* 索引初始为空，按收到的顺序追加。若缺口后已有更新日志，可能需要先回滚到缺口再顺序重放。只核对最终状态，允许中途出现后续已修复的不一致。

## 证明和证据

[Model.lean](Reorg/Model.lean) 证明重复增删的幂等性、旧分支移除不会误删新分支上的同笔交易，以及仅作用于分叉区间的任意投递不会改变此前的索引。`recovery_after_outage` 假设已保存的前缀正确且低于回滚高度，后续操作局限于分叉区间，规范链重建无重复。回滚后按顺序完整补扫规范链后缀，即使再任意重放已知日志，结果也与全量重建相等。定理允许任意历史和不同的分支长度。其他操作序列由可执行程序直接比较完整列表。

信任给定的规范区块头、过滤结果完整性、载荷真实性和同链假设。未证明共识、最终性、区块哈希计算、收据包含关系、支付授权或在线 RPC 可用性。列表模型适合有限离线记录，大输入可能超出内核计算限制。

**在此离线区间模型下达到 L5。** 除了 CLI 和内核证书，还有本地 EVM 重放及与 Python 字典模型对比的 [246 组差分测试](tests/replay.py)。可选客户端实验使用 Node 24 和 npm 安装锁定的 Ganache 开发依赖。客户端仅在进程内运行，Node 可能提示 µWS 回退到 JavaScript 实现。

```sh
npm ci --ignore-scripts --no-audit
node scripts/capture.mjs | cmp - examples/fork-replay.json
```

[采集脚本](scripts/capture.mjs) 部署 LOG0 合约，保存快照，打包两笔交易，再回退快照、挖出空块、重新打包其中一笔交易并写入不同的末条日志。收据、区块字段和区间查询来自 Ganache。移除标记、断线、投递次序和回滚操作由脚本注入。为兼容相邻项目样例，模拟链 ID 设为 8453。

## 钱包与支付联跑

在相邻目录的 [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls) 和 [lean-agent-payments](https://github.com/shencebebetterme/lean-agent-payments) 分别运行 `lake build`，再在本仓库运行 `python3 scripts/bridge.py`。脚本将新旧两次入链分别放入合成钱包和 x402 记录。两次均有 `walletConfirmed=true`、`canDeliver=true`，但与已核对区间中的完整日志对照后，旧分支 `canonicalLog=false`，新分支为 `true`。该实验展示多种证据的区别，不涉及实际资金。

有深度限制的 JSON 解析器和十六进制辅助函数改编自 Apache-2.0 项目 [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls/tree/5921a26eb3374214fce9998dd92a405fdb7ea1fa/Wallet)。
