# Lean Reorg

[简体中文](README.zh-CN.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory) · [Apache-2.0](LICENSE)

Verify how an Ethereum indexer handles added, removed and repeated logs across forks and reconnects. Lean proves that recovery produces the same ordered index as a full rebuild given a trusted canonical window, a retained prefix and a complete ordered backfill.

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-reorg)

## Offline check

Use Elan with [Lean 4.35.0](lean-toolchain) and Python 3.10+ with its standard library. The test script also needs Bash.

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

## Wallet and payment example

Build [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls) and [lean-agent-payments](https://github.com/shencebebetterme/lean-agent-payments) in sibling directories with `lake build`. Run `python3 scripts/bridge.py` to check both branches and insert each inclusion into synthetic wallet and x402 records. Both yield `walletConfirmed=true` and `canDeliver=true`. Comparing the full log against the recovered window gives `canonicalLog=false` for the old inclusion and `true` for the replacement. No funds move.

The bounded JSON parser and hex helpers adapt Apache-2.0 code from [lean-wallet-calls](https://github.com/shencebebetterme/lean-wallet-calls/tree/5921a26eb3374214fce9998dd92a405fdb7ea1fa/Wallet).
