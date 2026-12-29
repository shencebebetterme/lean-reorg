"""Test byte binding and independently refute the faulty typed records in Lean."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from receipts import project

if not __debug__:
    raise RuntimeError("tests require Python assertions")


def fixture(name):
    return Path(f"examples/receipt-{name}.json")


def run(code, *args):
    result = subprocess.run([sys.executable, "-S", "scripts/receipts.py", *args],
                            capture_output=True, text=True, timeout=150)
    assert result.returncode == code, (result, args)
    return json.loads(result.stdout)


def mismatch(recording, proof):
    original = proof.read_bytes()
    assert run(2, recording, "--verify", proof)["reason"] == "certificate mismatch"
    assert original == proof.read_bytes()


def refutations(root):
    # Build from validated literals only. Never include a submitted Lean file.
    inputs = "".join(f"def {name} : Window := {project(json.loads(fixture(name).read_bytes()))}\n"
                     for name in ("window", "narrow", "collision", "stale", "omission"))
    source = """import Reorg.Receipts
open Reorg Reorg.Receipts
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000
""" + inputs + """
example : window ≠ narrow := by decide +kernel

-- A genuine disagreement between the two RPC methods, with equal counts.
example : collision.observed.length = collision.expectedCount := by decide +kernel
example : audit collision ≠ true := by decide +kernel
example : ¬ Corresponds collision := by
  intro h
  have complete := h.coverage collision.blocks[0] (List.getElem_mem _)
  have wrong := complete.dense 3 collision.blocks[0].logs[3] rfl
  exact absurd wrong (by decide +kernel)

-- Even with a matching transaction hash or an ordered prefix, refresh is wrong.
example : stale.observed[0].txHash = window.observed[0].txHash := rfl
example : audit stale ≠ true := by decide +kernel
example : ¬ Corresponds stale := by
  intro h
  exact absurd (h.refresh []) (by decide +kernel)
example : audit omission ≠ true := by decide +kernel
example : ¬ Corresponds omission := by
  intro h
  exact absurd (h.refresh []) (by decide +kernel)

-- Erase only the reverted transaction's receipt. The filtered index and
-- scan remain identical, so refute the stronger coverage statement.
def missingReceipt := { window with blocks := window.blocks.modify 1 fun b =>
  { b with receipts := b.receipts.dropLast } }
example : missingReceipt.observed = window.observed ∧ missingReceipt.index = window.index :=
  ⟨rfl, rfl⟩
example : audit missingReceipt ≠ true := by decide +kernel
example : ¬ Corresponds missingReceipt := by
  intro h
  have complete := h.coverage missingReceipt.blocks[1] (List.getElem_mem _)
  obtain ⟨r, slot⟩ := complete.forward 1 missingReceipt.blocks[1].transactions[1] rfl
  have impossible : none = some r := slot.located
  contradiction

-- Conversely, a second copy of that empty receipt cannot take another slot.
def extraReceipt := { window with blocks := window.blocks.modify 1 fun b =>
  { b with receipts := b.receipts ++ b.receipts.drop 1 } }
example : extraReceipt.index = window.index := rfl
example : audit extraReceipt ≠ true := by decide +kernel
example : ¬ Corresponds extraReceipt := by
  intro h
  have complete := h.coverage extraReceipt.blocks[1] (List.getElem_mem _)
  have slot := complete.backward 2 extraReceipt.blocks[1].receipts[2] rfl
  exact absurd slot.index (by decide +kernel)
"""
    path = root / "Controls.lean"
    path.write_text(source)
    subprocess.run(["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", path],
                   check=True, timeout=120)


with TemporaryDirectory(prefix="receipt-test-") as tmp:
    root = Path(tmp)
    window = fixture("window")
    narrow = fixture("narrow")
    issued = root / "Issued.lean"
    second = root / "Second.lean"
    report = run(0, window, "--write", issued)
    assert report == dict(valid=True, reason="ok", chainId=31337, fromBlock=4, toBlock=7,
                          blocks=4, transactions=4, receipts=4, reverted=1,
                          receiptLogs=9, matched=4, observed=4)
    assert run(0, narrow, "--write", second) == run(0, narrow, "--verify", second)
    raw, proof = window.read_bytes(), issued.read_bytes()
    assert hashlib.sha256(raw).hexdigest().encode() in proof
    assert b"by decide +kernel" in proof and b"audit_sound checked" in proof
    assert b"ReceiptReplay" in proof and str(window).encode() not in proof
    run(2, window, "--write", issued)
    assert issued.read_bytes() == proof
    mismatch(window, second)
    mismatch(narrow, issued)
    moved = root / "moved.json"
    moved.write_bytes(raw)
    assert run(0, moved, "--verify", issued) == report
    moved.write_bytes(raw + b"\n")
    alt = root / "Other.lean"
    assert run(0, moved, "--write", alt) == run(0, moved, "--verify", alt) == report
    assert proof != alt.read_bytes()
    mismatch(window, alt)
    mismatch(moved, issued)
    moved.write_bytes(raw.replace(b"0x7a69", b"0x7A69"))
    assert run(0, moved) == report
    mismatch(moved, issued)

    bad_proof = root / "Untrusted.lean"
    marker = root / "executed"
    for damaged in (proof[:-1], proof + f'#eval IO.FS.writeFile "{marker}" "yes"\n'.encode(),
                    proof.replace(b"Query.mk 4 7", b"Query.mk 4 6")):
        bad_proof.write_bytes(damaged)
        mismatch(window, bad_proof)
        assert not marker.exists()

    for name, reason, diff in (("collision", "receipt_log_index", 3),
                               ("omission", "missing_log", 2), ("stale", "foreign_log", 0)):
        dest = root / f"Rejected-{name}.lean"
        rejection = run(1, fixture(name), "--write", dest)
        assert run(1, fixture(name), "--verify", dest) == rejection
        assert b"audit_rejected rejected" in dest.read_bytes()
        assert hashlib.sha256(fixture(name).read_bytes()).hexdigest().encode() in dest.read_bytes()
        mismatch(window, dest)
        mismatch(narrow, dest)
        assert rejection["reason"] == reason and rejection["firstDifference"] == diff
        if name == "collision":
            assert rejection["detail"] == dict(block=5, transaction=1, receiptLogIndex=0, expectedLogIndex=3)
            assert rejection["actual"]["logIndex"] == 3 and rejection["receipt"]["logIndex"] == 0
        mismatch(fixture(name), issued)

    rejected = root / "Rejected-collision.lean"
    mismatch(fixture("omission"), rejected)
    moved.write_bytes(fixture("collision").read_bytes() + b"\n")
    other_rejection = root / "ChangedRejection.lean"
    assert run(1, moved, "--write", other_rejection) == run(1, moved, "--verify", other_rejection)
    mismatch(moved, rejected)
    mismatch(fixture("collision"), other_rejection)
    bad_proof.write_bytes(rejected.read_bytes() + f'#eval IO.FS.writeFile "{marker}" "yes"\n'.encode())
    mismatch(fixture("collision"), bad_proof)
    assert not marker.exists()

    unsupported = root / "Unsupported.lean"
    for malformed in (raw + b"\xff", raw + b" " * 131072, raw + b"{}", b'{"a":0,"a":0}', b"NaN",
                      raw.replace(b'"transactions"', b'"unknown"'),
                      raw.replace(b'"removed": false', b'"removed": true')):
        moved.write_bytes(malformed)
        assert run(2, moved, "--write", unsupported)["reason"] == "malformed"
        assert not unsupported.exists()
    refutations(root)
    print("Verified two measured windows and byte binding. Kernel refuted both audit and "
          "correspondence on the Ganache collision, stale fork, short scan and missing or repeated empty receipt.")
