"""Run three local executables against the same re-mined transaction."""
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
wallet = ROOT.parent / "lean-wallet-calls"
payments = ROOT.parent / "lean-agent-payments"


def run(repo, exe, obj):
    out = subprocess.run([repo / ".lake/build/bin" / exe], input=json.dumps(obj) + "\n",
                         text=True, capture_output=True, check=True)
    return json.loads(out.stdout)


def main():
    trace = json.loads((ROOT / "examples/fork-replay.json").read_text())
    report = run(ROOT, "reorg", trace)
    assert report["valid"] and report["method"] == "recovery"
    previous = json.loads((ROOT / "examples/before-revert.json").read_text())
    assert run(ROOT, "reorg", previous)["valid"]
    assert previous["chainId"] == trace["chainId"] and previous["blocks"][0] == trace["blocks"][0]
    logs = [e for b in trace["blocks"] for e in b["logs"]]
    old = trace["events"][2]["log"]
    assert old in previous["blocks"][1]["logs"]
    new, = [e for e in logs if e["transactionHash"] == old["transactionHash"]]
    outcomes = []
    for entry in (old, new):
        # The call attribution and settlement messages remain synthetic.
        batch = json.loads((wallet / "examples/atomic.json").read_text())
        request = batch["send"]["request"]["params"][0]
        assert request["chainId"] == trace["chainId"]
        request["calls"] = [{"to": entry["address"], "data": entry["data"]}]
        item = batch["evidence"]["journal"][0]
        item.update(transactionIndex=entry["transactionIndex"], callIndices=[0])
        receipt = item["receipt"]
        receipt.update({k: entry[k] for k in ("transactionHash", "blockHash", "blockNumber")})
        receipt["logs"] = [{k: entry[k] for k in ("address", "data", "topics")}]
        batch["evidence"]["journal"] = [item]
        batch["polls"][-1]["response"]["result"]["receipts"] = [receipt]
        checked = run(wallet, "wallet", batch)
        assert checked["confirmed"] and checked["transactionByCall"] == [entry["transactionHash"]]
        payment = json.loads((payments / "examples/x402.json").read_text())
        assert payment["mandate"]["network"] == f'eip155:{report["chainId"]}'
        for key in ("first", "second"):
            payment[key]["response"]["transaction"] = checked["transactionByCall"][0]
        settled = run(payments, "payments", payment)
        assert settled["canDeliver"]
        outcomes.append({"walletConfirmed": checked["confirmed"], "canDeliver": settled["canDeliver"],
                         "canonicalLog": entry in logs, "blockNumber": entry["blockNumber"]})
    assert [r["canonicalLog"] for r in outcomes] == [False, True]
    print(json.dumps({"transaction": new["transactionHash"], "observations": outcomes}))


if __name__ == "__main__":
    main()
