# Lean Reorg

重放以太坊分叉和断线重连，把恢复后的日志索引与给定规范链的全量重建结果逐条比较。

[English](README.md) · [收据核验](#用交易收据核验区间扫描) · [分叉重放](#离线验证) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **同样三条日志，Ganache 的交易收据编号为 0–2，`eth_getLogs` 返回的编号却是 3–5。**

第 5 块的两笔交易各产生三条日志。按 `(blockHash, logIndex)` 给收据日志建索引，三个键都会重复。更新补扫检查点前，先用同样的条件过滤逐笔收据中的日志，再与区间查询结果核对。

用 Elan 安装 [Lean 4.35.0](lean-toolchain)，准备 Python 3.10 及以上版本。在仓库根目录离线运行，只需 Python 标准库。

```sh
lake build
python3 -S scripts/receipts.py examples/receipt-window.json

# 反例，预期退出码 1
python3 -S scripts/receipts.py examples/receipt-collision.json
```

| Ganache 记录 | 收据命中数 / 查询返回数 | 退出码 | 关键 JSON 字段 |
| --- | ---: | ---: | --- |
| [第 4–7 块，带过滤条件](examples/receipt-window.json) | 4 / 4 | 0 | `receiptLogs=9`、`valid=true` |
| [第 5 块，两笔交易](examples/receipt-collision.json) | 6 / 6 | 1 | `reason=receipt_log_index`、`firstDifference=3` |

第二笔交易的收据又从 0 开始编号。[整块序号检查](Reorg/ReceiptModel.lean#L148)在第四条日志处发现冲突，`detail` 中显示 `receiptLogIndex=0`、`expectedLogIndex=3`。应保留两份响应，查清差异后再为该块建立索引。

以上命令只输出判定。[签发并复验证书](#用交易收据核验区间扫描)可进一步核对基于给定区块和收据的 [Lean 证明](Reorg/Receipts.lean#L147)。

## 离线验证

索引器在分叉后重连时，可以对照给定的规范链窗口，重放新增、移除和重复投递的日志。严格模式证明回滚并完整有序地补扫后，恢复出的索引与全量重建一致。运行测试脚本还需要 Bash。

```sh
lake build
.lake/build/bin/reorg --require-recovery examples/fork-replay.json
.lake/build/bin/reorg --compare examples/before-revert.json
./scripts/check.sh
.lake/build/bin/reorg examples/missing-backfill.json  # 预期退出 1
```

正例恢复三条日志。[漏扫反例](examples/missing-backfill.json)只剩两条，输出 `reason=log_mismatch`、`firstDifference=2`（从零计数），预期第 5 块的日志，实际为空。诊断信息用十进制。

| 模式 | 成功时的含义 |
| --- | --- |
| `--require-recovery` | `method=recovery` 证明回滚保留了正确前缀，补扫完整，每一段迟到通知都不改变结果。 |
| `--compare` | `method=comparison` 对任意投递顺序直接比较最终索引和全量重建。 |
| 默认 | 恢复条件成立就使用恢复证明，否则使用直接比较。查看 `method` 即可区分。 |

两种模式都会核对区块链结构和日志身份。只扫描一次全部规范区间的记录可以通过直接比较，但会因缺少回滚恢复过程而在严格模式下得到 `recovery_conditions`。在 CI 中要求断线恢复证明时请使用严格模式。

| 退出码 | 检查结果 |
| --- | --- |
| 0 | 通过所选模式 |
| 1 | 链结构错误（`canonical_chain`）、日志身份冲突（`event_identity`）、索引不同或恢复条件缺失 |
| 2 | 输入格式、调用方式或读写错误 |

省略文件名时逐行读写 JSON，返回全部行中最大的退出码。单文件检查成功后可写入尚不存在的证书路径。

## 将证书与原始文件绑定

可参考 [LeanFactory 复验指南](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-reorg)，或在 `lake build` 后直接核对分叉记录。

```sh
d=$(mktemp -d)
.lake/build/bin/reorg --require-recovery --certificate "$d/Fork.lean" examples/fork-replay.json
python3 scripts/verify.py --require-recovery examples/fork-replay.json "$d/Fork.lean"
```

生成和验证时选择同一模式。[复核脚本](scripts/verify.py) 读取一份原文字节快照，用 CLI 重新生成证书，并在 Python 中独立解析 JSON，重新构造固定格式的 Lean 证明。逐字节比对包含原始输入的十六进制副本。即使只追加一个换行、修改链 ID 标签，或在证书末尾追加 Lean 代码，也会输出 `certificate_mismatch` 并退出 1。脚本只将自己在私有目录重新构造的证明交给 Lean。请勿直接执行收到的 Lean 文件。

Lean 内核用 `decide +kernel` 在解码后的链 ID、区块和操作上复验 `accepted`。脚本核对 `consistent` 的公理依赖只含 `propext`、`Classical.choice` 和 `Quot.sound`。成功退出 0，错配或证明失败退出 1，格式、调用或读写错误退出 2。[证书测试](tests/certificates.py)还单独改动本地生成证明中的回滚高度，确认即使绕过字节比对，内核也拒绝错误结论。

## 恢复证明

[Recovery.lean](Reorg/Recovery.lean) 找到最后一次回滚，并向前找出仅作用于该高度及以上的最长连续操作段。回滚高度必须位于规范区间，允许该高度的新块为空。程序核对下列局部条件。

1. 此段操作开始前的索引覆盖保留前缀，按高度和日志序号严格递增。其后的分叉区间增删、补扫和回滚不改变该前缀。
2. 回滚后紧接一次严格有序的补扫，覆盖全部规范链后缀。覆盖性通过双向成员检查确定，且规范链全量重建无重复。
3. 再往后的每个操作只能添加或补扫已知日志，或移除不存在的日志。旧分支的迟到移除符合这一条件，即使同一交易已在新分支上重新入链。

`recovery_sound` 使用 [recovery_after_outage](Reorg/Model.lean) 和迟到通知不变性，推出 `Stages` 以及最终相等。严格模式的判定条件不比较最终重放与全量答案。`Stages` 给出回滚后保留的索引、准确的补扫后缀，并证明补扫刚结束时及收到任意多条后续通知时，索引都等于全量重建。直接比较模式的证书使用 `comparison_sound`，只对最终状态作出结论。

## 交易重新入块后才收到旧日志的移除通知

一笔交易先在第 3 块发出日志。分叉替换该块后，同一笔交易又在第 4 块入链。这时第 3 块的移除通知迟到了。如果按交易哈希删除，就会误删新日志。重放[回退前记录](examples/before-revert.json)与 [Ganache 分叉记录](examples/fork-replay.json)，可以核对**有序日志索引**能否恢复成给定规范链区间的全量重建结果。

下图取自[重放记录](examples/fork-replay.json)，只列交易哈希前缀。
迟到的移除通知指向旧分支的第 3 块，索引应保留新分支第 4 块的记录。

```mermaid
flowchart TD
    B["块 2"] --> O["旧块 3 · 0xeb47a294"]
    O --> P["旧块 4 · 0xf185b077"]
    B --> N["新块 3 · 空块"]
    N --> R["新块 4 · 0xeb47a294"]
    R --> S["新块 5 · 0xa30b4f87"]
```

## 记录格式

[Wire.lean](Reorg/Wire.lean) 读取本项目封装的 Ethereum JSON-RPC 返回对象。全程应使用同一条链和同一日志过滤条件。

* `chainId` 是非零十六进制数量。`blocks` 是非空连续区间，包含空块。每块含 `eth_getBlockByNumber` 的 `number`、`hash`、`parentHash`，并附上 `eth_getLogs` 的 `logs`。检查父子链接、哈希唯一性、日志所属区块、日志序号严格递增及交易序号非递减。可选的 `transactions` 必须是哈希数组，对应区块 RPC 第二参数为 false。提供时会核对日志引用的交易槽位，省略时只能检查已观察到的交易。已知交易不能占用两个规范块。
* 日志包含 `blockNumber`、`blockHash`、`transactionHash`、`transactionIndex`、`logIndex`、`address`、`topics`、`data` 和布尔值 `removed`。数量使用最短 0x 十六进制表示，最多 256 位。字节串统一转小写，哈希和主题各 32 字节，地址 20 字节。暂不支持待入链日志。其他区块和日志字段保留在原文字节中，未为其定义模型语义。
* `events` 按接收顺序排列，每项只有一个键。`{"log": ...}` 根据移除标记按**完整日志**增删。重复添加和删除不存在的日志均无影响。`{"rollback":"0x3"}` 删除第 3 块及之后的全部日志。`{"scan":[...]}` 按顺序追加未移除日志，跳过完全相同的已有记录。规范链和补扫中禁止已移除日志。索引初始为空。
* 即使后来被回滚，投递也必须对同一区块哈希的高度、交易槽位以及每个日志序号的完整载荷保持一致。指向已知规范块的投递必须出现在该块的给定日志中。参见 [Model.lean](Reorg/Model.lean) 的 `event_slot_unique`、`canonical_delivery` 和 `transaction_slot`。

## 证据与边界

**在此离线区间模型下达到 L5。** [离线差分测试](tests/replay.py)使用 Python 有序字典独立核对 446 组操作，模拟按交易哈希误删的错误，并拒绝被回滚掩盖的身份冲突。使用 Node 24 和 npm 可重跑本地 EVM。

```sh
npm ci --ignore-scripts --no-audit
./scripts/check-ganache.sh
```

[采集脚本](scripts/capture.mjs) 部署 LOG0 合约，保存快照，打包两笔交易，再回退快照、挖出空块、重新打包其中一笔交易并写入不同的末条日志。在各分支仍有效时，脚本用收据、单块日志和区间查询交叉检查完整区块返回值与交易槽位。测试逐字节核对三份采集记录。移除标记、断线、投递次序和回滚由脚本注入。为兼容相邻项目样例，模拟链 ID 设为 8453。Ganache 可能提示回退到 JavaScript 实现。

信任规范链选择、过滤结果完整性、同链假设和 RPC 载荷真实性。两种 JSON 解析器及字节比对位于内核之外。未证明共识、收据包含关系、区块哈希计算、最终性、旧分支祖先关系、支付授权或在线服务可用性。成对检查和内核归约适合有限离线区间。

## 用交易收据核验区间扫描

**在收据窗口模型下达到 L5。** 用开头两份本地 Ganache 7.9.2 实测记录，分别签发一致与冲突的证书。检查器要求**过滤前**的日志序号在整块内连续。过滤后的结果可以只含序号 0 和 2，跳过 1。

```sh
lake build
d=$(mktemp -d)
python3 -S scripts/receipts.py examples/receipt-window.json --write "$d/Window.lean"
python3 -S scripts/receipts.py examples/receipt-window.json --verify "$d/Window.lean"
python3 -S scripts/receipts.py examples/receipt-narrow.json
python3 -S scripts/receipts.py examples/receipt-collision.json --write "$d/Fault.lean"  # 退出 1
python3 -S scripts/receipts.py examples/receipt-collision.json --verify "$d/Fault.lean"  # 退出 1
```

| 记录 | 收据日志数 | 命中数 / 返回数 | 结果 |
| --- | ---: | ---: | --- |
| [第 4–7 块](examples/receipt-window.json) | 9 | 4 / 4 | 通过，含空块、重新入块以及执行回退的交易 |
| [第 6–7 块](examples/receipt-narrow.json) | 6 | 1 / 1 | 通过，地址和按位置匹配的主题条件均不同 |
| [序号冲突](examples/receipt-collision.json) | 6 | 6 / 6 | 原样保留 RPC 观测，检出 `receipt_log_index` |
| [旧分支](examples/receipt-stale.json) | 9 | 4 / 4 | 首笔交易哈希相同，位置 0 仍报 `foreign_log` |
| [提前结束](examples/receipt-omission.json) | 9 | 4 / 2 | 位置 2 漏掉第 7 块的日志，报 `missing_log` |

[命令行工具](scripts/receipts.py)输出 JSON。退出 0 表示一致，退出 1 表示业务校验失败。正确复验一份反例证书也退出 1。`--write` 和 `--verify` 都用 `--trust=0` 重跑 Lean。格式不支持、读写错误和验证错误退出 2，证书错配或源码改动报 `certificate mismatch`。生成时请使用新路径。两套解析器必须得到同一个类型化记录，证书另用 SHA-256 绑定原始 UTF-8 字节。验证器先逐字节比对证书，只把自己重新构造的证明交给 Lean。

### 收据证书证明的性质

[检查器](Reorg/ReceiptModel.lean)核对闭区间和父子链接，双向检查交易与收据槽位。每条日志必须来自执行成功的收据，过滤前的日志序号须在整块内连续。还要逐条核对扫描结果来自收据、满足过滤条件，并检查结果严格有序、长度等于逐笔收据命中数之和。

[可靠性证明](Reorg/Receipts.lean)由这些条件推出有序扫描恰好等于过滤后的收据全量重建。如果仍有遗漏，把漏项加入无重复的扫描结果就会得到一个比全集还大的子集。对**任意**回滚前索引，回滚再扫描的结果都等于保留前缀加重建区间。中途的操作只涉及分叉区间时，结论在收到任意多条满足稳定条件的迟到通知后仍成立。回滚会清除起始高度及以上全部日志，因此扫描应覆盖到目标链尖。

对序号冲突样例，[`audit_rejected`](Reorg/Receipts.lean#L270) 通过反向定理 `audit_complete` 证明 `ReceiptReplay.inconsistent`。两边虽各有六条日志，给定窗口仍不满足完整规范。[测试](tests/receipt_certificates.py)还只删除了一笔执行回退交易的无日志收据。扫描和重建索引均不变，但交易槽位已无法完整覆盖。

### 记录和复验边界

[解析器](Reorg/ReceiptWire.lean)只接收样例列出的投影字段。使用非零 `chainId`，所有记录来自同一条链。

* `query` 的 `fromBlock` 和 `toBlock` 是十六进制高度。`address` 可省略、写单个地址或候选数组。`topics` 可省略，最多指定四个位置。每个位置可写一个主题、候选数组或 `null`。`null` 要求这个位置**确实存在**，不限制其值。每个候选数组含 1–8 项，未指定的尾部主题不受限制。
* `blocks` 包含每个高度，保留 `eth_getBlockByNumber` 的 `number`、`hash`、`parentHash` 和完整交易哈希数组 `transactions`。按交易顺序附上 `eth_getTransactionReceipt` 的结果 `receipts`，保留 `blockNumber`、`blockHash`、`transactionHash`、`transactionIndex`、`status`（0x0 或 0x1）和 `logs`。执行回退的收据不得含日志。
* `observed` 是按条件查询得到的 `eth_getLogs` 结果。两处日志都使用上文的九个字段，且 `removed: false`。上限为 128 KiB JSON、16 块、32 笔交易、32 份收据、每种来源 32 条日志和每条日志 256 字节数据。不支持待入链日志、区块标签或仅按哈希查询。

信任查询意图、选定的规范区块头和完整交易数组、收据载荷的真实性与完整性，以及内核外的解析和字节绑定。扫描完整性由上述输入推出。如果来源同时从收据和扫描中删去同一条末尾日志，检查可能通过。未核验收据根、执行 EVM、证明共识或最终性，也未证明起始高度以下的前缀正确。

用 Node 24.15.0 将[本地采集结果](scripts/capture-receipts.mjs)写入新目录，即可复现五份文件。旧分支和提前结束两个案例刻意把新分支收据与旧分支或较短区间的真实扫描配对。序号冲突来自同一块的原始观测。全程不访问公共链，不使用凭据。

```sh
npm ci --ignore-scripts --no-audit --no-fund
d=$(mktemp -d)
node scripts/capture-receipts.mjs "$d/windows"
python3 -S tests/receipt_windows.py --ganache
```

[差分测试](tests/receipt_windows.py)逐字节核对五份文件，并把 550 次实时查询与独立的 Python 收据过滤器和 Lean 可执行程序对照。离线套件在已保存的收据上核对同样的 550 组条件，并拒绝 864 个单条漏扫案例、39 个其他业务反例和 41 份格式错误的记录。

## 钱包与支付联跑

在相邻目录的 [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls) 与 [lean-agent-payments](https://github.com/shencebebetterme/lean-agent-payments) 分别运行 `lake build`，再在本仓库运行 `python3 scripts/bridge.py`。脚本核对两个分支，将新旧两次入链分别放入合成钱包和 x402 记录。两次均有 `walletConfirmed=true`、`canDeliver=true`，但与恢复后的完整日志对照，旧分支 `canonicalLog=false`，新分支为 `true`。不涉及实际资金。

有深度限制的 JSON 解析器和十六进制辅助函数改编自 Apache-2.0 项目 [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls/tree/5921a26eb3374214fce9998dd92a405fdb7ea1fa/Wallet)。

[Apache-2.0](LICENSE)
