"""Offline regression and differential tests with an independent insertion-ordered dict."""
import copy
import json
import random
import subprocess
from pathlib import Path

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


assert run(GOOD, 0)["valid"]
bad = run(BAD, 1)
assert bad["reason"] == "log_mismatch" and bad["firstDifference"] == 2
assert bad["expected"]["blockNumber"] == 5 and bad["actual"] is None


def batch(cases, status):
    lines = [json.dumps(obj) if isinstance(obj, dict) else obj for obj in cases]
    proc = subprocess.run([EXE], input="\n".join(lines) + "\n", capture_output=True, text=True)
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
assert all(x["reason"] == "canonical_chain" for x in batch(broken, 1))

malformed = ['{"events":[],"events":[]}', "null", "{", dict(trace, chainId="0x00"),
             dict(trace, events=[{"rollback":"0x2","scan":[]}]),
             dict(trace, events=[{"scan":[events[4]["log"]]}])]
for key, value in (("address","0x00"), ("data","0x0"), ("topics",["0x"+"00"*32]*5),
                   ("removed",1), ("transactionHash","0x"), ("logIndex","0x00")):
    malformed.append(dict(trace, events=[{"log":dict(canonical[0], **{key:value})}]))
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
for plan, result in zip(plans, batch([dict(trace, events=p) for p in plans], 1)):
    actual = reference(plan)
    assert result["valid"] == (actual == canonical), (plan,result)
    diff = next((i for i,(a,b) in enumerate(zip(actual,canonical)) if a != b),
                min(len(actual),len(canonical)) if len(actual) != len(canonical) else None)
    assert result["indexed"] == len(actual) and result["firstDifference"] == diff
print(f"{len(plans)} differential schedules, {len(broken)} broken chains, {len(malformed)} malformed inputs")
