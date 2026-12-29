# Lean Reorg

[简体中文](README.zh-CN.md) · [Lean Portfolio](https://github.com/shencebebetterme/lean-portfolio) · [Apache-2.0](LICENSE)

A transaction emits a log in block 3. A fork replaces the block, and the same transaction lands in block 4. A delayed removal for block 3 then arrives. Deleting by transaction hash loses a valid log. [Replay this Ganache recording](examples/fork-replay.json) and compare the resulting **ordered log index** with a full rebuild from a supplied canonical window.

## Offline check

Elan installs Lean 4.35.0 from [lean-toolchain](lean-toolchain). After installation, the default suite needs only Lean, Python 3.10+, Bash and ordinary Unix tools.

```sh
lake build
.lake/build/bin/reorg examples/fork-replay.json
./scripts/check.sh
.lake/build/bin/reorg examples/missing-backfill.json  # expected exit 1
```

The good replay retains three logs. The [truncated scan](examples/missing-backfill.json) retains two. The checker reports `reason=log_mismatch`, `firstDifference=2` (zero-based), an expected block 5 entry and no actual entry. A broken header chain or inconsistent canonical ordering gives `canonical_chain`. Diagnostics use decimal numbers.

| Exit | Meaning |
| --- | --- |
| 0 | Well-formed window and exact final equality |
| 1 | Inconsistent canonical window or different index |
| 2 | Bad input, usage or I/O error |

With no arguments the executable reads one JSON document per line, prints one JSON result per line and exits with the maximum code. Use a fresh certificate path. A successful single-file check emits normalized Lean literals and proofs.

```sh
dir=$(mktemp -d)
.lake/build/bin/reorg --certificate "$dir/Fork.lean" examples/fork-replay.json
lake env lean "$dir/Fork.lean"
```

The kernel reduces `check` using `decide +kernel`, then derives `consistent` from `sound`. The certificate covers the decoded block list and actions. The parser, file provenance, chain ID label and correspondence to raw JSON remain external. The suite also changes the rollback height in a generated certificate and requires Lean to reject it.

## Recording contract

[Wire.lean](Reorg/Wire.lean) consumes a local wrapper around **Ethereum JSON-RPC result objects**. See the [complete example](examples/fork-replay.json). Use one chain and one log filter throughout.

* `chainId` is a nonzero hex quantity. `blocks` is a nonempty consecutive window including empty blocks, each with `number`, `hash`, `parentHash` from `eth_getBlockByNumber` and `logs` from `eth_getLogs`. The checker checks links, distinct hashes, block tags, strictly increasing log indices and nondecreasing transaction indices.
* A log has `blockNumber`, `blockHash`, `transactionHash`, `transactionIndex`, `logIndex`, `address`, `topics`, `data` and a Boolean `removed`. Quantities use minimal 0x hex up to 256 bits. Byte strings normalize to lowercase. Hashes and topics are 32 bytes, addresses are 20 bytes. Pending logs are unsupported. Additional block/log fields are ignored.
* `events` is a chronological array. Each object has one key. `{"log": ...}` adds or removes a **full entry** according to its flag. An identical add or a removal of an absent entry does nothing. `{"rollback":"0x3"}` drops every entry at height 3 or later. `{"scan":[...]}` applies an ordered array of live logs, skipping exact duplicates. Removed entries are forbidden in scans and canonical data.
* The index starts empty. New entries append in delivery order. A gap before newer entries can require rewinding and replaying the suffix in order. The verdict concerns the final state. Temporary inconsistencies that later disappear are allowed.

## Proof and evidence

[Model.lean](Reorg/Model.lean) proves duplicate add/remove idempotence, preservation of a re-mined entry under removal on a different branch, and prefix preservation under arbitrary deliveries confined to the fork region. In `recovery_after_outage`, assume a correct saved prefix below the cutoff, later actions confined to the suffix, and a duplicate-free canonical rebuild. Rolling back and scanning the complete canonical suffix in order yields exactly the full rebuild, even after another scan of any already-known entries. The theorem quantifies over histories and both branch lengths. For other schedules the executable compares the full lists directly.

The supplied canonical headers, filter completeness, honest payloads and common chain are trusted. No consensus, finality, block hashing, receipt inclusion, payment authorization or live RPC availability is proved. This list model suits bounded offline traces. Large inputs may exceed kernel reduction limits.

**L5 for the recorded-window profile.** The CLI and kernel certificate build on a local EVM replay and [246 differential delivery schedules](tests/replay.py) against a Python dictionary model. To reproduce the optional client run with Node 24 and npm, install the pinned Ganache dev dependency. It runs in-process without a public endpoint. Node may print a µWS fallback warning.

```sh
npm ci --ignore-scripts --no-audit
node scripts/capture.mjs | cmp - examples/fork-replay.json
```

[Capture](scripts/capture.mjs) deploys a local LOG0 emitter, saves a snapshot, mines two transactions, reverts, mines an empty block, re-mines one transaction and emits a different final log. Receipts, block fields and range scans come from Ganache. The removal flags, outage, delivery order and rollback event are injected. The simulated chain uses ID 8453 for fixture compatibility.

## Wallet and payment example

Build [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls) and [lean-agent-payments](https://github.com/shencebebetterme/lean-agent-payments) in sibling directories with `lake build`. Run `python3 scripts/bridge.py`. It places each inclusion into synthetic wallet and x402 records. Both yield `walletConfirmed=true` and `canDeliver=true`. Comparing the full log with the checked window gives `canonicalLog=false` for the old branch and `true` for the replacement. This demonstrates separate evidence requirements. No funds move.

The bounded JSON parser and hex helpers adapt Apache-2.0 code from [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls/tree/5921a26eb3374214fce9998dd92a405fdb7ea1fa/Wallet).
