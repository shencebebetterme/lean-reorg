#!/usr/bin/env python3
"""Audit an offline receipt window and issue or verify a source-bound Lean proof."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from verify import ROOT, array, hash32, live, octets, quantity, unique_object

EXE = ROOT / ".lake/build/bin/receipt-check"
MAX_BYTES = 128 * 1024
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def fail(reason, detail=None):
    report = {"valid": False, "reason": reason}
    if detail is not None:
        report["detail"] = str(detail)
    print(json.dumps(report))
    return 2


def choice(value, render):
    if value is None:
        return "none"
    items = value if isinstance(value, list) else [value]
    if not 1 <= len(items) <= 8:
        raise ValueError("invalid number of alternatives")
    return "(some " + array(items, render) + ")"


def query(value):
    if "address" in value and value["address"] is None:
        raise ValueError("invalid address")
    address = choice(value.get("address"), lambda x: octets(x, 20))
    topics = array(value.get("topics", []), lambda x: choice(x, hash32))
    fields = [quantity(value["fromBlock"]), quantity(value["toBlock"]), address, topics]
    return "(Query.mk " + " ".join(fields) + ")"


def receipt(value):
    success = {"0x0": "false", "0x1": "true"}[value["status"]]
    fields = [quantity(value["blockNumber"]), hash32(value["blockHash"]),
              hash32(value["transactionHash"]), quantity(value["transactionIndex"]),
              success, array(value["logs"], live)]
    return "(Receipt.mk " + " ".join(fields) + ")"


def frame(value):
    fields = [quantity(value["number"]), hash32(value["hash"]), hash32(value["parentHash"]),
              array(value["transactions"], hash32), array(value["receipts"], receipt)]
    return "(Frame.mk " + " ".join(fields) + ")"


def project(data):
    """Reconstruct the term independently of the Lean decoder. Only emit
    constructor names, lists, numerals, booleans and validated hex strings."""
    fields = [quantity(data["chainId"]), query(data["query"]), array(data["blocks"], frame),
              array(data["observed"], live)]
    return "(Window.mk " + " ".join(fields) + ")"


def source(raw, literal, valid):
    witness, result, condition, claim, rule = (
        ("checked", "result", "audit sample = true", "Corresponds sample", "audit_sound")
        if valid else
        ("rejected", "inconsistent", "¬ audit sample = true", "¬ Corresponds sample", "audit_rejected")
    )
    return f"""import Reorg.Receipts
open Reorg Reorg.Receipts
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
-- json-sha256 {hashlib.sha256(raw).hexdigest()}
namespace ReceiptReplay
def sample : Window := {literal}
theorem {witness} : {condition} := by decide +kernel
theorem {result} : {claim} := {rule} {witness}
end ReceiptReplay
#print axioms ReceiptReplay.{witness}
#print axioms ReceiptReplay.{result}
""".encode("utf-8")


def check_kernel(trusted, valid):
    # Only our reconstruction in a private directory is passed to Lean.
    with tempfile.TemporaryDirectory(prefix="reorg-receipts-") as tmp:
        proof = Path(tmp) / "Verified.lean"
        proof.write_bytes(trusted)
        result = subprocess.run(["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", proof],
                                capture_output=True, text=True, cwd=ROOT, timeout=120)
    if result.returncode:
        raise ValueError("kernel rejected certificate: " + (result.stdout + result.stderr)[:1200])
    names = ("checked", "result") if valid else ("rejected", "inconsistent")
    for theorem in names:
        match = re.search(r"'ReceiptReplay\." + theorem + r"' depends on axioms: \[([^\]]*)\]", result.stdout)
        if not match or set(match[1].split(", ")) - AXIOMS:
            raise ValueError("unexpected axiom report for " + theorem)


def run(args):
    with args.trace.open("rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        return fail("malformed", "input exceeds 128 KiB")
    try:
        data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (ValueError, RecursionError) as exc:
        return fail("malformed", exc)
    result = subprocess.run([EXE], input=raw, capture_output=True, cwd=ROOT, timeout=30)
    if result.returncode not in (0, 1, 2):
        return fail("checker error")
    report = json.loads(result.stdout)
    if result.returncode in (0, 1):
        valid = result.returncode == 0
        if report["valid"] is not valid:
            return fail("inconsistent checker response")
        literal = project(data)
        if report.pop("literal") != literal:
            return fail("projection mismatch")
        if args.write is not None or args.verify is not None:
            trusted = source(raw, literal, valid)
            if args.verify is not None:
                with args.verify.open("rb") as supplied:
                    if supplied.read(len(trusted) + 1) != trusted:
                        return fail("certificate mismatch")
            check_kernel(trusted, valid)
            if args.write is not None:
                with args.write.open("xb") as out:
                    out.write(trusted)
    print(json.dumps(report, sort_keys=True))
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("trace", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", metavar="NEW.lean", type=Path)
    mode.add_argument("--verify", metavar="PROOF.lean", type=Path)
    try:
        return run(parser.parse_args())
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.TimeoutExpired) as exc:
        return fail("verification error", exc)


if __name__ == "__main__":
    sys.exit(main())
