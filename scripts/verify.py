#!/usr/bin/env python3
"""Verify a byte-bound certificate. Never send a supplied file to Lean."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / ".lake/build/bin/reorg"


def quantity(value):
    if not re.fullmatch(r"0x(?:0|[1-9a-fA-F][0-9a-fA-F]{0,63})", value):
        raise ValueError("invalid quantity")
    return str(int(value, 16))


def octets(value, size=None):
    if not re.fullmatch(r"0x(?:[a-fA-F0-9]{2})*", value) or (
            size is not None and len(value) != 2 + 2 * size):
        raise ValueError("invalid hex bytes")
    return '"' + value.lower() + '"'


def hash32(value):
    return octets(value, 32)


def array(items, emit):
    if not isinstance(items, list):
        raise ValueError("expected array")
    return "[" + ", ".join(emit(item) for item in items) + "]"


def entry(e):
    if len(e["topics"]) > 4 or type(e["removed"]) is not bool:
        raise ValueError("invalid topics or removed flag")
    fields = [quantity(e["blockNumber"]), hash32(e["blockHash"]), hash32(e["transactionHash"]),
              quantity(e["transactionIndex"]), quantity(e["logIndex"]), octets(e["address"], 20),
              array(e["topics"], hash32), octets(e["data"])]
    return "(Entry.mk " + " ".join(fields) + ")"


def live(e):
    if e["removed"] is not False:
        raise ValueError("removed log in canonical block or scan")
    return entry(e)


def block(b):
    txs = "(some " + array(b["transactions"], hash32) + ")" if "transactions" in b else "none"
    fields = [quantity(b["number"]), hash32(b["hash"]), hash32(b["parentHash"]),
              array(b["logs"], live), txs]
    return "(Block.mk " + " ".join(fields) + ")"


def action(event):
    if set(event) == {"log"}:
        name = "removed" if event["log"]["removed"] else "added"
        return f"(Action.{name} {entry(event['log'])})"
    if set(event) == {"rollback"}:
        return f"(Action.rollback {quantity(event['rollback'])})"
    if set(event) == {"scan"}:
        return f"(Action.scan {array(event['scan'], live)})"
    raise ValueError("invalid action")


def unique_object(pairs):
    obj = dict(pairs)
    if len(pairs) != len(obj):
        raise ValueError("duplicate JSON key")
    return obj


def project(raw, method):
    """Independently render every modeled field using only fixed syntax, hex and numerals."""
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    if set(data) != {"chainId", "blocks", "events"} or quantity(data["chainId"]) == "0":
        raise ValueError("invalid recording")
    test, proof = {"recovery": ("checkRecovery", "recovery_sound"),
                   "comparison": ("compareIndex", "comparison_sound")}[method]
    stages = "Stages blocks events ∧ " if method == "recovery" else ""
    return (
        "import Reorg.Recovery\nopen Reorg\nset_option maxRecDepth 10000\n"
        "set_option maxHeartbeats 4000000\n"
        f"-- json-utf8-hex {raw.hex()}\n"
        f"def chainId : Nat := {quantity(data['chainId'])}\n"
        f"def blocks : List Block := {array(data['blocks'], block)}\n"
        f"def events : List Action := {array(data['events'], action)}\n"
        f"theorem accepted : {test} chainId blocks events = true := by decide +kernel\n"
        f"theorem consistent : recordingValid chainId blocks events = true ∧ {stages}replay events = rebuild blocks :=\n"
        f"  {proof} accepted\n"
        "#print axioms consistent\n"
    ).encode("utf-8")


def verify(args):
    raw = args.trace.read_bytes()
    supplied = args.certificate.read_bytes()
    with tempfile.TemporaryDirectory(prefix="reorg-") as temp:
        snapshot = Path(temp) / "Trace.json"
        snapshot.write_bytes(raw)
        generated = Path(temp) / "Generated.lean"
        result = subprocess.run([EXE, *args.mode, "--certificate", generated, snapshot],
                                cwd=ROOT, capture_output=True)
        if result.returncode == 2:
            print("invalid_trace", result.stdout.decode(errors="replace").strip(), file=sys.stderr)
            return 2
        if result.returncode != 0 or supplied != generated.read_bytes():
            print("certificate_mismatch", file=sys.stderr)
            return 1
        method = json.loads(result.stdout)["method"]
        trusted = project(raw, method)
        if trusted != supplied:
            print("projection_mismatch", file=sys.stderr)
            return 1
        # Only compile the fixed template reconstructed by this verifier.
        # The candidate's name and contents are never passed to Lean.
        fresh = Path(temp) / "Verified.lean"
        fresh.write_bytes(trusted)
        proof = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", fresh],
                               cwd=ROOT, capture_output=True, text=True)
        axioms = re.search(r"'consistent' depends on axioms: \[([^\]]*)\]", proof.stdout)
        if (proof.returncode or not axioms or
                set(axioms[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}):
            print("kernel_rejected", proof.stdout, proof.stderr, file=sys.stderr)
            return 1
        print(f"verified method={method} bytes={len(raw)}")
        print(proof.stdout.strip())
        return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--require-recovery", dest="mode", action="store_const",
                       const=["--require-recovery"])
    modes.add_argument("--compare", dest="mode", action="store_const", const=["--compare"])
    parser.set_defaults(mode=[])
    parser.add_argument("trace", type=Path)
    parser.add_argument("certificate", type=Path)
    try:
        return verify(parser.parse_args())
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as exc:
        print(f"verification_error {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
