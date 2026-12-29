"""Offline regression and differential tests with an independent insertion-ordered dict."""
import copy
import json
import random
import subprocess
from pathlib import Path

if not __debug__:
    raise RuntimeError("tests require Python assertions")

EXE = ".lake/build/bin/reorg"
GOOD = Path("examples/fork-replay.json")
BAD = Path("examples/missing-backfill.json")
trace = json.loads(GOOD.read_text())
events = trace["events"]
canonical = [e for b in trace["blocks"] for e in b["logs"]]


def run(file, code):
    res = subprocess.run([EXE, file], capture_output=True, text=True)
    assert res.returncode == code, res
    return json.loads(res.stdout)


assert run(GOOD, 0)["method"] == "recovery"
previous = json.loads(Path("examples/before-revert.json").read_text())
assert run("examples/before-revert.json", 0)["method"] == "comparison"
assert previous["chainId"] == trace["chainId"] and previous["events"] == events[:4]
assert previous["blocks"][0] == trace["blocks"][0]
assert previous["blocks"][1]["logs"][0] == events[2]["log"]
assert previous["blocks"][2]["logs"][0] == events[3]["log"]
bad = run(BAD, 1)
assert bad["reason"] == "log_mismatch" and bad["firstDifference"] == 2
assert bad["expected"]["blockNumber"] == 5 and bad["actual"] is None


def batch(cases, status, *args):
    lines = [json.dumps(obj) if isinstance(obj, dict) else obj for obj in cases]
    proc = subprocess.run([EXE, *args], input="\n".join(lines) + "\n", capture_output=True, text=True)
    assert proc.returncode == status, proc
    reports = [json.loads(line) for line in proc.stdout.splitlines()]
    assert len(reports) == len(lines)
    return reports


broken = []
for key, value in (("parentHash", "0x" + "00"*32), ("number", "0x7"), ("hash", trace["blocks"][0]["hash"])):
    t = copy.deepcopy(trace)
    t["blocks"][1][key] = value
    broken.append(t)
t = copy.deepcopy(trace)
t["blocks"][-1]["logs"] *= 2
broken.append(t)
t = copy.deepcopy(trace)
t["blocks"][0]["logs"][0]["blockNumber"] = "0x3"
broken.append(t)
broken.append(dict(trace, blocks=[]))
# Match every event to the corrupted canonical data. Plain list equality would accept.
for issue in ("repeatTx", "badSlot", "txAlias", "twoHashes", "twoSlots", "duplicateTx", "cycle"):
    t = copy.deepcopy(trace)
    base, _, mined, final = t["blocks"]
    if issue == "repeatTx":
        final["logs"][0]["transactionHash"] = final["transactions"][0] = mined["transactions"][0]
    if issue == "badSlot":
        final["logs"][0]["transactionIndex"] = "0x1"
    if issue == "txAlias":
        mined["transactions"][0] = base["transactions"][0]
    if issue in ("twoHashes", "twoSlots"):
        del base["transactions"]
        other = dict(base["logs"][0], logIndex="0x1")
        other["transactionHash" if issue == "twoHashes" else "transactionIndex"] = (
            "0x" + "ab"*32 if issue == "twoHashes" else "0x1")
        base["logs"].append(other)
    if issue == "duplicateTx":
        final["transactions"] *= 2
    if issue == "cycle":
        base["parentHash"] = final["hash"]
    t["events"] = [{"scan": [e for block in t["blocks"] for e in block["logs"]]}]
    broken.append(t)
assert all(x["reason"] == "canonical_chain" for x in batch(broken, 1))

malformed = ['{"events":[],"events":[]}', "null", "{", dict(trace, chainId="0x00"),
             dict(trace, events=[{"rollback":"0x2","scan":[]}]),
             dict(trace, events=[{"scan":[events[4]["log"]]}])]
for key, value in (("address","0x00"), ("data","0x0"), ("topics",["0x"+"00"*32]*5),
                   ("removed",1), ("transactionHash","0x"), ("logIndex","0x00")):
    malformed.append(dict(trace, events=[{"log":dict(canonical[0], **{key:value})}]))
for value in (None, [{"hash": "0x" + "00"*32}], ["0x01"]):
    t = copy.deepcopy(trace)
    t["blocks"][0]["transactions"] = value
    malformed.append(t)
malformed.extend([dict(trace, chainId="0x0"), dict(trace, chainId="0x1" + "0"*64),
                  '{"chainId":"0x1","chain\\u0049d":"0x2","blocks":[],"events":[]}'])
mixed = batch([trace, json.loads(BAD.read_text()), *malformed], 2)
assert [x["reason"] for x in mixed[:2]] == ["ok","log_mismatch"]
assert all(x["reason"] == "malformed" for x in mixed[2:])


def reference(actions):
    live = {}
    for event in actions:
        if "rollback" in event:
            live = {k:v for k,v in live.items() if int(v["blockNumber"],16) < int(event["rollback"],16)}
            continue
        for e in event["scan"] if "scan" in event else [event["log"]]:
            item = dict(e, removed=False)
            key = json.dumps(item, sort_keys=True)
            if e["removed"]:
                live.pop(key, None)
            else:
                live[key] = item
    return list(live.values())


rng = random.Random(9917)
pool = [*canonical, events[2]["log"], events[3]["log"]]
plans = [events, events[:5]+events[6:], [events[0], events[0], *events[6:]],
         [{"scan":canonical[::-1]}], [{"scan":canonical}, {"log":dict(canonical[0],removed=True)}],
         [{"scan":[dict(canonical[0], data="0x"), *canonical[1:]]}]]
for i in range(240):
    plan = []
    for _ in range(rng.randrange(20)):
        choice = rng.choice(pool)
        plan.append(rng.choice([{"log":dict(choice, removed=rng.choice([True,False]))},
                                {"rollback":hex(rng.randrange(2,7))},
                                {"scan":rng.choices(pool,k=rng.randrange(4))}]))
    if i % 3 == 0:
        plan.extend([{"rollback":"0x2"},{"scan":canonical},{"scan":rng.choices(canonical,k=4)}])
    plans.append(plan)
cases = [dict(trace, events=p) for p in plans]
regular = batch(cases, 1)
compared = batch(cases, 1, "--compare")
strict = batch(cases, 1, "--require-recovery")
for plan, result, direct, recovery in zip(plans, regular, compared, strict):
    actual = reference(plan)
    assert result["valid"] == (actual == canonical), (plan,result)
    assert direct["valid"] == result["valid"] and direct["method"] == "comparison"
    assert not recovery["valid"] or (result["valid"] and result["method"] == "recovery")
    diff = next((i for i,(a,b) in enumerate(zip(actual,canonical)) if a != b),
                min(len(actual),len(canonical)) if len(actual) != len(canonical) else None)
    assert result["indexed"] == len(actual) and result["firstDifference"] == diff

# Identity conflicts in a discarded suffix used to pass, even without a
# corresponding canonical slot. An exact final state cannot excuse them.
base, mined, final = canonical
old, orphan = pool[-2:]
assert old["transactionHash"] == mined["transactionHash"]
assert old["blockHash"] != mined["blockHash"]
conflicts = [
    dict(orphan, blockHash=base["blockHash"]),
    dict(orphan, blockHash=trace["blocks"][1]["hash"], blockNumber="0x3"),
    dict(orphan, blockHash=trace["blocks"][0]["parentHash"]),
    dict(orphan, blockNumber="0x9"),
    dict(orphan, data="0xdead"),
    dict(orphan, logIndex="0x1", transactionIndex="0x1"),
    dict(orphan, logIndex="0x1", transactionHash=old["transactionHash"]),
    dict(old, removed=True, topics=["0x" + "01"*32]),
    dict(mined, removed=True, address="0x" + "02"*20),
]
discarded = [dict(trace, events=events[:5] + [{"log": e}] + events[5:]) for e in conflicts]
assert all(reference(t["events"]) == canonical for t in discarded)
for flag in ("--compare", "--require-recovery"):
    assert all(r["reason"] == "event_identity" for r in batch(discarded, 1, flag))

# A delayed removal keyed only by transaction hash erases the newly mined log.
before_late = reference(events[:7])
wrong = {e["transactionHash"]: e for e in before_late}
del wrong[events[7]["log"]["transactionHash"]]
assert list(wrong.values()) == [base, final]
assert reference(events[:8]) == canonical
assert batch([dict(trace, events=events[:8])], 0, "--require-recovery")[0]["indexed"] == 3

# Schedules with the correct final list but no single complete recovery scan.
fallback = [
    [{"scan":canonical}],
    events[:6] + [{"scan":[mined]}, {"scan":[final]}],
    events[:6] + [{"scan":[mined,mined,final]}],
    events + [{"log":dict(final, removed=True)}, {"log":final}],
    [{"rollback":"0x1"}, {"scan":canonical}],
]
assert all(reference(p) == canonical for p in fallback)
fallback_cases = [dict(trace, events=p) for p in fallback]
assert all(r["method"] == "comparison" for r in batch(fallback_cases, 0))
assert all(r["reason"] == "recovery_conditions" and r["firstDifference"] is None
           for r in batch(fallback_cases, 1, "--require-recovery"))

# Prefix loss, wrong cutoff, out-of-order scan and late removal on the live branch.
failed = [events[2:], events[:5] + [{"rollback":"0x5"}] + events[6:],
          events[:6] + [{"scan":[final,mined]}], events + [{"log":dict(mined, removed=True)}]]
assert all(reference(p) != canonical for p in failed)
assert all(r["reason"] == "log_mismatch" for r in
           batch([dict(trace, events=p) for p in failed], 1, "--require-recovery"))

# A filtered log index may skip numbers. Multiple entries from one tx are valid.
multi = copy.deepcopy(trace)
second = dict(base, logIndex="0x7", data="0xabcd", topics=["0x" + "cd"*32])
multi["blocks"][0]["logs"].append(second)
multi["events"].insert(2, {"log": second})
reverse = copy.deepcopy(multi)
reverse["events"][:3] = [{"log":second}, {"log":base}]
assert batch([reverse], 1, "--require-recovery")[0]["firstDifference"] == 0
compact = copy.deepcopy(trace)
for block in compact["blocks"]:
    del block["transactions"]
empty = dict(trace, blocks=trace["blocks"][1:2], events=[events[5], {"scan":[]}])
full = dict(trace, events=[{"rollback":"0x2"}, {"scan":canonical}])
assert all(r["valid"] for r in batch([multi, compact, empty, full], 0, "--require-recovery"))

# Random old-branch noise, arbitrary late duplicate scans, discarded branches
# beyond the new tip, and a missing scan entry even if a later overlap repairs it.
recoveries, corrupt = [], []
longer = dict(orphan, blockNumber="0x8", blockHash="0x" + "77"*32)
fork_pool = [old, orphan, longer, mined, final]
for _ in range(100):
    past = [events[0]] * rng.randint(1, 4)
    for _ in range(rng.randrange(16)):
        x = rng.choice(fork_pool)
        past.append(rng.choice([{"log":dict(x, removed=rng.choice([True,False]))},
                                {"rollback":hex(rng.randrange(3,10))},
                                {"scan":rng.choices(fork_pool,k=rng.randrange(5))}]))
    tail = [{"scan":rng.choices(canonical,k=5)}, {"log":dict(old,removed=True)},
            {"log":rng.choice(canonical)}]
    plan = past + [events[5], events[6]] + tail
    assert reference(plan) == canonical
    recoveries.append(dict(trace, events=plan))
    corrupt.append(dict(trace, events=past + [events[5], {"scan":[mined]}] + tail))
assert all(r["valid"] and r["indexed"] == 3 for r in batch(recoveries, 0, "--require-recovery"))
assert all(not r["valid"] for r in batch(corrupt, 1, "--require-recovery"))
for case, checked in zip(corrupt, batch(corrupt, 1, "--compare")):
    assert checked["valid"] == (reference(case["events"]) == canonical)
print(f"{len(plans) + len(recoveries) + len(corrupt)} differential schedules, "
      f"{len(broken)} broken chains, {len(conflicts)} identity conflicts, "
      f"{len(malformed)} malformed inputs, {len(fallback)} comparison-only schedules")
