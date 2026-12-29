"""Independent filters over measured receipt data and structural fault injection."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("tests require Python assertions")


def load(label):
    return json.loads(Path(f"examples/receipt-{label}.json").read_bytes())


def batch(traces, code):
    lines = [item if isinstance(item, str) else json.dumps(item) for item in traces]
    result = subprocess.run([".lake/build/bin/receipt-check", "--stream"], input="\n".join(lines) + "\n",
                            capture_output=True, text=True, timeout=90)
    assert result.returncode == code, (result.returncode, result.stderr, result.stdout[:1000])
    reports = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(reports) == len(traces)
    return reports


def selected(query, log):
    def matches(test, value):
        return test is None or value in (test if isinstance(test, list) else [test])

    wanted = query.get("topics", [])
    return (int(query["fromBlock"], 16) <= int(log["blockNumber"], 16) <= int(query["toBlock"], 16)
            and matches(query.get("address"), log["address"])
            and len(log["topics"]) >= len(wanted)
            and all(matches(test, log["topics"][i]) for i, test in enumerate(wanted)))


def flatten(t):
    return [e for b in t["blocks"] for r in b["receipts"] for e in r["logs"]]


window = load("window")
narrow = load("narrow")
all_logs = flatten(window)
assert len(all_logs) == 9
for observed in (window, narrow):
    assert observed["observed"] == [e for e in all_logs if selected(observed["query"], e)]
assert window["observed"][0]["transactionHash"] == load("stale")["observed"][0]["transactionHash"]
assert window["observed"][0]["blockHash"] != load("stale")["observed"][0]["blockHash"]
assert load("omission")["observed"] == window["observed"][:2]

# The collision is a measured disagreement. Keep it intact. As a control,
# changing only the second receipt's indices to block-global offsets suffices.
collision = load("collision")
raw = flatten(collision)
assert [int(e["logIndex"], 16) for e in raw] == [0, 1, 2, 0, 1, 2]
assert collision["observed"] == [dict(e, logIndex=hex(i)) for i, e in enumerate(raw)]
renumbered = deepcopy(collision)
for i, e in enumerate(flatten(renumbered)):
    e["logIndex"] = hex(i)
assert batch([renumbered], 0)[0]["valid"]

# Cross all ten nonempty intervals with address disjunctions, positional
# wildcards, insufficient arity, missing clauses and alternative topics.
a, b = all_logs[0]["address"], all_logs[3]["address"]
one, middle, end = all_logs[0]["topics"]
two = all_logs[2]["topics"][0]
other = all_logs[1]["topics"][2]
assert a != b and one != two and end != other
addresses = [None, a, b, [a, b], ["0x" + "33" * 20]]
topics = [[], [None], [one], [two], [[one, two]], [middle], [None, middle], [one, None, other],
          [[two, one], None, end], [two, None, [end, other]], [None, None, None, None]]
valid, missing = [], []
for start, stop in product(range(4, 8), repeat=2):
    if start > stop:
        continue
    for address, constraints in product(addresses, topics):
        query = dict(fromBlock=hex(start), toBlock=hex(stop), topics=constraints)
        if address is not None:
            query["address"] = address
        wanted = [e for e in all_logs if selected(query, e)]
        trial = dict(window, blocks=window["blocks"][start - 4:stop - 3], query=query, observed=wanted)
        valid.append(trial)
        # Remove at every possible position, preserving order and full identity.
        for i in range(len(wanted)):
            missing.append(dict(trial, observed=wanted[:i] + wanted[i + 1:]))
assert len(valid) == 550
if sys.argv[1:]:
    if sys.argv[1:] != ["--ganache"]:
        raise SystemExit("usage: python3 tests/receipt_windows.py [--ganache]")
    with TemporaryDirectory(prefix="reorg-filter-") as tmp:
        folder = Path(tmp) / "live"
        requests = json.dumps([trial["query"] for trial in valid])
        subprocess.run(["node", "scripts/capture-receipts.mjs", folder, "--queries"],
                       input=requests, text=True, check=True, timeout=90)
        for label in ("window", "narrow", "stale", "omission", "collision"):
            name = "receipt-" + label + ".json"
            assert (folder / name).read_bytes() == (Path("examples") / name).read_bytes()
        live = json.loads((folder / "receipt-queries.json").read_bytes())
        for trial, actual in zip(valid, live, strict=True):
            assert actual == trial["observed"], (trial["query"], len(actual), len(trial["observed"]))
            trial["observed"] = actual
        print(f"Compared {len(live)} live Ganache eth_getLogs responses against receipt filters")
for trial, report in zip(valid, batch(valid, 0), strict=True):
    assert report["valid"] and report["matched"] == report["observed"] == len(trial["observed"])
for report in batch(missing, 1):
    assert report["reason"] == "missing_log" and report["actual"] != report["receipt"]
    assert report["observed"] + 1 == report["matched"]

# Structural faults include receipts and entries excluded by the query.
# The old scan and the filtered rebuild can agree perfectly in these cases.
faults = []


def mutate(reason):
    t = deepcopy(window)
    faults.append((reason, t))
    return t


mutate("block_range")["blocks"].pop(0)  # missing empty block
mutate("block_range")["query"]["toBlock"] = "0x" + "f" * 64
mutate("block_range")["query"]["fromBlock"] = "0x8"
mutate("block_range")["blocks"][2]["number"] = "0x5"
mutate("block_range")["chainId"] = "0x0"
mutate("canonical_chain")["blocks"][0]["parentHash"] = window["blocks"][3]["hash"]
mutate("canonical_chain")["blocks"][2]["parentHash"] = window["blocks"][0]["hash"]
mutate("canonical_chain")["blocks"][3]["hash"] = window["blocks"][1]["hash"]
mutate("canonical_chain")["blocks"][3]["transactions"][0] = window["blocks"][1]["transactions"][1]
mutate("receipt_coverage")["blocks"][1]["receipts"].pop()  # the reverted transaction
mutate("receipt_coverage")["blocks"][1]["receipts"].reverse()
mutate("receipt_coverage")["blocks"][1]["receipts"].append(window["blocks"][1]["receipts"][1])
mutate("receipt_coverage")["blocks"][1]["receipts"][1]["transactionIndex"] = "0x0"
mutate("receipt_coverage")["blocks"][1]["transactions"].pop()
mutate("receipt_coverage")["blocks"][1]["receipts"][1]["transactionHash"] = "0x" + "44" * 32
mutate("receipt_identity")["blocks"][1]["receipts"][1]["blockHash"] = window["blocks"][0]["hash"]
mutate("receipt_identity")["blocks"][1]["receipts"][1]["blockNumber"] = "0x4"
mutate("receipt_identity")["blocks"][2]["receipts"][0]["status"] = "0x0"
for key, value in (("transactionIndex", "0x3"), ("blockHash", "0x" + "22" * 32),
                   ("blockNumber", "0x7"), ("transactionHash", "0x" + "11" * 32)):
    mutate("receipt_identity")["blocks"][2]["receipts"][0]["logs"][2][key] = value
mutate("receipt_log_index")["blocks"][2]["receipts"][0]["logs"][0]["logIndex"] = "0x1"
mutate("receipt_log_index")["blocks"][1]["receipts"][0]["logs"].pop(1)
mutate("receipt_log_index")["blocks"][2]["receipts"][0]["logs"].reverse()
for key, value in (("data", "0x00"), ("transactionIndex", "0x2"), ("address", b),
                   ("blockHash", "0x" + "11" * 32), ("topics", [one]), ("logIndex", "0x5")):
    mutate("foreign_log")["observed"][0][key] = value
mutate("filter_violation")["observed"].insert(1, all_logs[1])
mutate("filter_violation")["query"]["address"] = b
mutate("filter_violation")["query"]["topics"] = [one]
mutate("scan_order")["observed"].reverse()
mutate("scan_order")["observed"][1] = window["observed"][0]  # same length, repeated match
mutate("missing_log")["observed"].clear()
mutate("missing_log")["query"].pop("topics")
mutate("missing_log")["query"].pop("address")
reports = batch([t for _, t in faults], 1)
for (reason, _), report in zip(faults, reports, strict=True):
    assert report["reason"] == reason and not report["valid"], (reason, report)
assert any(r["reason"] == "receipt_coverage" and "firstDifference" not in r for r in reports)

duplicate = json.dumps(window).replace('"chainId":', '"chain\\u0049d": "0x1", "chainId":')
malformed = ["null", "{", "[]", duplicate,
             dict(window, unknown=1), dict(window, blocks=window["blocks"] * 5),
             dict(window, observed=window["observed"] * 9), dict(window, chainId="0x00"),
             dict(window, chainId="0x1" + "0" * 64)]


def bad():
    t = deepcopy(window)
    malformed.append(t)
    return t


for key, value in (("blockHash", window["blocks"][0]["hash"]), ("address", []), ("address", None),
                   ("address", [a] * 9), ("address", "0x00"), ("topics", [None] * 5), ("topics", [[]]),
                   ("topics", [[one] * 9]), ("topics", [[None]]), ("fromBlock", "latest"),
                   ("toBlock", None), ("topics", "0x"), ("topics", ["0x00"])):
    bad()["query"][key] = value
for key in ("number", "hash", "transactions", "receipts"):
    del bad()["blocks"][0][key]
for key, value in (("status", "0x2"), ("status", True), ("logs", None), ("transactionIndex", "0x00")):
    bad()["blocks"][1]["receipts"][0][key] = value
for key, value in (("data", "0x0"), ("data", "0x" + "00" * 257), ("topics", [one] * 5),
                   ("topics", ["0x00"]), ("removed", 0), ("removed", True), ("extra", 1)):
    bad()["observed"][0][key] = value
bad()["blocks"][2]["receipts"][0]["logs"][0]["removed"] = True
bad()["blocks"][0]["transactions"] = ["0x" + "00" * 32] * 33
bad()["blocks"][0]["receipts"] = [window["blocks"][1]["receipts"][1]] * 33
bad()["blocks"][1]["receipts"][0]["logs"] *= 11
assert all(r["reason"] == "malformed" for r in batch(malformed, 2))

print(f"{len(valid)} receipt filter comparisons, {len(missing)} single omissions, "
      f"{len(faults)} domain faults and {len(malformed)} malformed windows checked")
