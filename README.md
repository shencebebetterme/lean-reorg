# Lean Reorg

Replay Ethereum forks and reconnects, then compare the recovered log index with a rebuild from the supplied canonical chain.

[简体中文](README.zh-CN.md) · [Receipt checks](#check-a-range-against-transaction-receipts) · [Fork replay](#offline-check) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **The same three logs had indices 0–2 in a Ganache receipt and 3–5 in `eth_getLogs`.**

In block 5, two transactions emitted three logs each. Indexing their receipts by `(blockHash, logIndex)` would reuse all three keys. Before advancing a backfill checkpoint, compare the range query with the filtered logs from every receipt.

Run offline from the repository root with [Lean 4.35.0](lean-toolchain) installed via Elan and Python 3.10+ (standard library only).

```sh
lake build
python3 -S scripts/receipts.py examples/receipt-window.json

# Counterexample, expected exit 1
python3 -S scripts/receipts.py examples/receipt-collision.json
```

| Ganache recording | Receipt matches / query results | Exit | Key JSON fields |
| --- | ---: | ---: | --- |
| [Filtered range, blocks 4–7](examples/receipt-window.json) | 4 / 4 | 0 | `receiptLogs=9`, `valid=true` |
| [Two transactions in block 5](examples/receipt-collision.json) | 6 / 6 | 1 | `reason=receipt_log_index`, `firstDifference=3` |

The second receipt restarts at zero. For the fourth log, the [block-wide index check](Reorg/ReceiptModel.lean#L148) reports `receiptLogIndex=0` and `expectedLogIndex=3` under `detail`. Keep both responses and resolve the discrepancy before indexing the block.

These commands report a verdict. [Issue and replay a certificate](#check-a-range-against-transaction-receipts) to check the [Lean proof](Reorg/Receipts.lean#L147) against the supplied blocks and receipts.

## Offline check

For an indexer reconnecting after a fork, replay additions, removals and duplicate deliveries against a supplied canonical window. The strict mode proves that rollback and a complete ordered backfill restore the same index as a full rebuild. The test script also needs Bash.

```sh
lake build
.lake/build/bin/reorg --require-recovery examples/fork-replay.json
.lake/build/bin/reorg --compare examples/before-revert.json
./scripts/check.sh
.lake/build/bin/reorg examples/missing-backfill.json  # expected exit 1
```

The recovered index contains three entries. The [truncated scan](examples/missing-backfill.json) leaves two. The checker reports `reason=log_mismatch`, `firstDifference=2` (zero-based), an expected entry in block 5 and no actual entry. Diagnostics use decimal numbers.

| Mode | Meaning of a successful check |
| --- | --- |
| `--require-recovery` | `method=recovery` proves the retained prefix, complete backfill and stability after every prefix of late deliveries. |
| `--compare` | `method=comparison` directly compares the final replay with a full rebuild for any delivery schedule. |
| Default | Use the recovery proof when its structural checks pass. Otherwise use comparison. Read `method` to distinguish them. |

Both paths validate the window and entry identities. A schedule with just one scan of the full window can pass comparison and fail strict recovery with `recovery_conditions`. Use the strict flag in CI when an outage recovery proof is required.

| Exit | Checker result |
| --- | --- |
| 0 | Accepted by the selected method |
| 1 | Broken chain (`canonical_chain`), contradictory event (`event_identity`), index mismatch or missing recovery premises |
| 2 | Input format, usage or I/O error |

Without a file, read one JSON document per line and return the maximum exit code. A successful single-file run can write a certificate to a fresh path.

## Bind a certificate to the original bytes

Use the [LeanFactory replay guide](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-reorg) or check the fork recording directly after `lake build`.

```sh
d=$(mktemp -d)
.lake/build/bin/reorg --require-recovery --certificate "$d/Fork.lean" examples/fork-replay.json
python3 scripts/verify.py --require-recovery examples/fork-replay.json "$d/Fork.lean"
```

Use the same mode for generation and verification. [verify.py](scripts/verify.py) snapshots the original bytes, regenerates the certificate with the CLI, and independently parses the JSON in Python to reconstruct a fixed Lean template. It compares all bytes, including a hex copy of the raw input. Adding one newline, changing a chain label or appending Lean code fails with `certificate_mismatch` and exit 1. The script only sends its own reconstruction in a private directory to Lean. Avoid running supplied Lean files directly.

The kernel checks `accepted` via `decide +kernel` over the decoded chain ID, blocks and actions. The verifier checks the axiom list of `consistent` against `propext`, `Classical.choice` and `Quot.sound`. Success returns 0, mismatches and failed proofs return 1, and malformed input, usage or I/O errors return 2. [Certificate tests](tests/certificates.py) include a controlled change to the rollback height that fails kernel reduction independently of the byte checks.

## What recovery proves

[Recovery.lean](Reorg/Recovery.lean) splits at the last rollback and identifies the longest preceding run confined to that height or above. The cutoff must occur in the canonical window, including when the replacement block is empty. The checker validates the following local facts.

1. Replay before that run covers the retained prefix in strict height and log-index order. Intervening additions, removals, scans and rewinds cannot edit the prefix.
2. The next action after rollback is one scan covering the canonical suffix in strict order. Coverage checks membership both ways and the canonical rebuild must have no duplicates.
3. Each later action adds or scans already-known entries or removes an absent entry. A late removal on the old branch qualifies even when the transaction hash appears on the new branch.

`recovery_sound` uses [recovery_after_outage](Reorg/Model.lean) and the late-delivery invariant to derive `Stages` and final equality. The strict predicate never tests the final replay against the answer. `Stages` exposes the retained index after rewind, exact suffix and equality immediately after backfill and after any number of late actions. The comparison certificate uses `comparison_sound` and makes only a final-state claim.

## A late removal after re-inclusion

A transaction emits a log in block 3. A fork replaces that block, and the same transaction lands in block 4. A delayed removal for block 3 then arrives. Deleting by transaction hash would erase the new log. Replay the [original branch](examples/before-revert.json) and the [Ganache fork](examples/fork-replay.json) to check recovery of the **ordered log index** against a supplied canonical window.

In the [replay](examples/fork-replay.json), transaction hashes below are abbreviated.
The late removal names block 3 on the old branch. The index must retain the entry in block 4 on the new branch.

```mermaid
flowchart TD
    B["Block 2"] --> O["Old 3 · 0xeb47a294"]
    O --> P["Old 4 · 0xf185b077"]
    B --> N["New 3 · empty"]
    N --> R["New 4 · 0xeb47a294"]
    R --> S["New 5 · 0xa30b4f87"]
```

## Recording contract

[Wire.lean](Reorg/Wire.lean) reads a local wrapper around Ethereum JSON-RPC results. Use one chain and one filter throughout.

* `chainId` is a nonzero hex quantity. `blocks` is a nonempty consecutive window including empty blocks, with `number`, `hash`, `parentHash` from `eth_getBlockByNumber` and `logs` from `eth_getLogs`. Links, distinct hashes, block tags, increasing log indices and nondecreasing transaction indices are checked. When present, `transactions` must be an array of hashes as returned with the second RPC argument set to false. Each log must reference the matching transaction slot. Without this array only observed log slots are checked. A known transaction cannot occupy two canonical blocks.
* A log carries `blockNumber`, `blockHash`, `transactionHash`, `transactionIndex`, `logIndex`, `address`, `topics`, `data` and a Boolean `removed`. Quantities use minimal 0x hex up to 256 bits. Byte strings normalize to lowercase. Hashes and topics are 32 bytes, addresses are 20 bytes. Pending logs are unsupported. Additional block/log fields remain in the byte envelope and have no modeled semantics.
* `events` is chronological. Each object has one key. `{"log": ...}` adds or removes a **full entry** according to its flag. Duplicate adds and absent removals do nothing. `{"rollback":"0x3"}` drops all entries at height 3 or later. `{"scan":[...]}` appends live entries in order, skipping exact duplicates. Canonical data and scans forbid removed logs. The index starts empty.
* Even discarded deliveries must agree on the height for each block hash, transaction slot identities and the complete payload at each block hash and log index. A delivery for a known canonical block must appear in its supplied logs. See `event_slot_unique`, `canonical_delivery` and `transaction_slot` in [Model.lean](Reorg/Model.lean).

## Evidence and limits

**L5 for the recorded-window profile.** The offline [differential suite](tests/replay.py) compares 446 schedules against a Python insertion-ordered dictionary, simulates deletion by transaction hash and rejects contradictory identities even when rollback hides the conflict. For a fresh run of the local EVM, use Node 24 and npm.

```sh
npm ci --ignore-scripts --no-audit
./scripts/check-ganache.sh
```

[Capture](scripts/capture.mjs) deploys a LOG0 emitter, saves a snapshot, mines two transactions, reverts, mines an empty block, re-mines one transaction and emits a different final log. On each branch it checks full block results and their transaction slots against receipts, individual log queries and a range scan. The script byte-compares all three recordings. Removal flags, outage, delivery order and rollback are injected. The simulated chain uses ID 8453 for fixture compatibility. Ganache may warn about falling back to its JavaScript implementation.

The caller trusts canonical selection, filter completeness, the shared chain and honest RPC payloads. The independent JSON decoders and byte comparison sit outside the kernel. No proof of consensus, receipt inclusion, block hashing, finality, old-branch ancestry, payment authorization or live service availability is supplied. Pairwise checks and kernel reduction target bounded offline windows.

## Check a range against transaction receipts

**Bounded L5 for the receipt window.** Use the two local Ganache 7.9.2 recordings above to certify agreement or a conflict. The checker requires consecutive log indices across each block **before** filtering. A filtered query can legitimately return indices 0 and 2 while skipping 1.

```sh
lake build
d=$(mktemp -d)
python3 -S scripts/receipts.py examples/receipt-window.json --write "$d/Window.lean"
python3 -S scripts/receipts.py examples/receipt-window.json --verify "$d/Window.lean"
python3 -S scripts/receipts.py examples/receipt-narrow.json
python3 -S scripts/receipts.py examples/receipt-collision.json --write "$d/Fault.lean"  # exit 1
python3 -S scripts/receipts.py examples/receipt-collision.json --verify "$d/Fault.lean"  # exit 1
```

| Recording | Receipt logs | Selected / returned | Outcome |
| --- | ---: | ---: | --- |
| [Blocks 4–7](examples/receipt-window.json) | 9 | 4 / 4 | Accepted. Includes an empty block, a re-inclusion and a reverted transaction. |
| [Blocks 6–7](examples/receipt-narrow.json) | 6 | 1 / 1 | Accepted with a different address and positional filter. |
| [Index collision](examples/receipt-collision.json) | 6 | 6 / 6 | `receipt_log_index` on unmodified RPC observations |
| [Old fork](examples/receipt-stale.json) | 9 | 4 / 4 | `foreign_log` at position 0. The first transaction hash still agrees. |
| [Short query](examples/receipt-omission.json) | 9 | 4 / 2 | `missing_log` at position 2 in block 7 |

[The CLI](scripts/receipts.py) reports JSON. Exit 0 means agreement and 1 means a domain failure, including a verified negative certificate. Both `--write` and `--verify` rerun Lean with `--trust=0`. Exit 2 covers malformed or unsupported input, I/O and verification errors. A stale pairing or edited proof reports `certificate mismatch`. Use a fresh output path. Two decoders must agree on the typed record. The issuer binds the original UTF-8 bytes by SHA-256. The verifier compares every byte of its own reconstruction before passing only that reconstruction to Lean.

### What the receipt certificate proves

[The checker](Reorg/ReceiptModel.lean) validates the inclusive range and parent links, transaction and receipt slots in both directions, successful origins of all logs and dense indices across each block. It then checks that each scan entry occurs in a receipt and meets the filter, that the scan is strictly ordered and that its length equals the sum of the per-receipt match counts.

[The soundness proof](Reorg/Receipts.lean) derives exact ordered equality with a filtered receipt rebuild. Any missing match would enlarge a duplicate-free subset beyond the size of that rebuild. Starting from **any** prior index, rollback and scan yield its retained prefix followed by the rebuilt range. This also holds through every prefix of stable late deliveries after intervening actions confined to the fork. The query should extend to the intended tip because rollback discards everything at or above the starting height.

For the collision, [`audit_rejected`](Reorg/Receipts.lean#L270) uses the converse `audit_complete` to prove `ReceiptReplay.inconsistent`. The supplied window fails the full specification even though both sources contain six logs. [Tests](tests/receipt_certificates.py) also remove just the reverted transaction’s empty receipt. The scan and rebuilt index remain identical, yet complete slot coverage becomes impossible.

### Recording and replay boundaries

[The decoder](Reorg/ReceiptWire.lean) requires exactly the projected fields in the examples. Use a nonzero `chainId` and one chain throughout.

* `query` has numeric hex `fromBlock` and `toBlock`, an optional `address` or list of alternatives, and up to four optional `topics` positions. Each position takes a topic, a list of alternatives or `null` for any **present** topic. Allow 1–8 choices per list. Unspecified trailing positions are unrestricted.
* `blocks` includes every height. Keep `number`, `hash`, `parentHash` and the full `transactions` hash array from `eth_getBlockByNumber`. Attach the ordered `receipts` from `eth_getTransactionReceipt`, keeping `blockNumber`, `blockHash`, `transactionHash`, `transactionIndex`, `status` (0x0 or 0x1) and `logs`. A reverted receipt has no logs.
* `observed` is the filtered `eth_getLogs` response. Both log sources use the nine fields above with `removed: false`. Bounds are 128 KiB of JSON, 16 blocks, 32 transactions, 32 receipts, 32 logs per source and 256 data bytes per log. Pending logs, block tags and hash-only queries are unsupported.

Trust the intended query, the chosen canonical headers and their full transaction arrays, the authenticity and completeness of receipt payloads, and external decoding and byte binding. Scan completeness is derived relative to those inputs. A provider could suppress the same trailing log from both sources. This proof does not authenticate receipt roots, execute EVM code, establish consensus or finality, or validate the prefix below the query.

To reproduce all five files with Node 24.15.0, run the [local capture](scripts/capture-receipts.mjs) into a new directory. The stale and short cases intentionally pair replacement-branch receipts with actual old-branch or shorter scans. The collision comes from one unmodified block. No public endpoint or credentials are used.

```sh
npm ci --ignore-scripts --no-audit --no-fund
d=$(mktemp -d)
node scripts/capture-receipts.mjs "$d/windows"
python3 -S tests/receipt_windows.py --ganache
```

The [differential test](tests/receipt_windows.py) checks the five files byte for byte and compares 550 live queries against a Python receipt filter and the Lean executable. The offline suite uses the same 550 filters on stored receipts and rejects 864 single-log omissions, 39 other domain faults and 41 malformed windows.

## Wallet and payment example

Build [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls) and [lean-agent-payments](https://github.com/shencebebetterme/lean-agent-payments) in sibling directories with `lake build`. Run `python3 scripts/bridge.py` to check both branches and insert each inclusion into synthetic wallet and x402 records. Both yield `walletConfirmed=true` and `canDeliver=true`. Comparing the full log against the recovered window gives `canonicalLog=false` for the old inclusion and `true` for the replacement. No funds move.

The bounded JSON parser and hex helpers adapt Apache-2.0 code from [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls/tree/5921a26eb3374214fce9998dd92a405fdb7ea1fa/Wallet).

[Apache-2.0](LICENSE)
