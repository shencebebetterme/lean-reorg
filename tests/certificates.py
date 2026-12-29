"""Exercise both certificate paths and the verifier's trust boundary."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("tests require Python assertions")

EXE = ".lake/build/bin/reorg"
GOOD = Path("examples/fork-replay.json")
OLD = Path("examples/before-revert.json")
BAD = Path("examples/missing-backfill.json")
STRICT = "--require-recovery"
COMPARE = "--compare"
VERIFY = [sys.executable, "scripts/verify.py"]


def run(code, *args):
    result = subprocess.run(args, text=True, capture_output=True)
    assert result.returncode == code, (args, result)
    return result


def mismatch(trace, candidate, mode=STRICT):
    result = run(1, *VERIFY, mode, trace, candidate)
    assert result.stderr.strip() == "certificate_mismatch", result


with tempfile.TemporaryDirectory(prefix="reorg-test-") as tmp:
    root = Path(tmp)
    cert = root / "Fork.lean"
    report = json.loads(run(0, EXE, STRICT, "--certificate", cert, GOOD).stdout)
    assert report["method"] == "recovery"
    source = cert.read_bytes()
    assert b"recovery_sound accepted" in source and b"compareIndex" not in source
    assert b"Stages blocks events" in source
    assert b"theorem accepted : checkRecovery" in source and b"by decide +kernel" in source
    assert b"def chainId : Nat := 8453\n" in source
    assert GOOD.read_bytes().hex().encode() in source
    result = run(0, *VERIFY, STRICT, GOOD, cert)
    assert "verified method=recovery" in result.stdout and "sorryAx" not in result.stdout
    print(result.stdout.strip())

    # A fresh destination is mandatory and invalid schedules may not emit evidence.
    run(2, EXE, "--certificate", cert, GOOD)
    assert cert.read_bytes() == source
    other = root / "Other.lean"
    run(1, EXE, STRICT, "--certificate", other, BAD)
    run(1, EXE, STRICT, "--certificate", other, OLD)
    assert not other.exists()
    run(0, EXE, COMPARE, "--certificate", other, OLD)
    assert b"comparison_sound accepted" in other.read_bytes()
    print(run(0, *VERIFY, COMPARE, OLD, other).stdout.strip())
    mismatch(OLD, other)
    mismatch(GOOD, cert, COMPARE)
    mismatch(GOOD, other)

    # Even ignored fields, different casing of normalized hex, or one byte of
    # extra whitespace change the binding. All altered inputs remain admissible.
    raw = GOOD.read_bytes()
    modified = root / "Changed.json"
    data = json.loads(raw)
    ignored = json.loads(raw)
    ignored["blocks"][0]["gasLimit"] = "0x99"
    normalized = json.loads(raw)
    h = normalized["blocks"][0]["hash"]
    normalized["blocks"][0]["hash"] = "0x" + h[2:].upper()
    alternate = dict(data, chainId="0x1")
    for variant in (raw + b"\n", *(json.dumps(t).encode() for t in (ignored, normalized, alternate))):
        modified.write_bytes(variant)
        run(0, EXE, STRICT, modified)
        mismatch(modified, cert)
    alternate_cert = root / "Alternate.lean"
    run(0, EXE, STRICT, "--certificate", alternate_cert, modified)
    assert b"def chainId : Nat := 1\n" in alternate_cert.read_bytes()
    # Grafting a new raw-byte comment onto another chain's valid proof fails.
    grafted = source.replace(raw.hex().encode(), modified.read_bytes().hex().encode())
    graft = root / "Graft.lean"
    graft.write_bytes(grafted)
    mismatch(modified, graft)
    modified.write_bytes(b'{"chainId":"0x1","events":[],"blocks":[]}\xff')
    run(2, EXE, modified)
    run(2, *VERIFY, modified, cert)
    run(2, *VERIFY, GOOD, root / "Absent.lean")

    # The verifier must reject untrusted Lean programs without executing them.
    sentinel = root / "unexpected-write"
    hostile = root / "Hostile.lean"
    hostile.write_bytes(source + f'#eval IO.FS.writeFile "{sentinel}" "executed"\n'.encode())
    mismatch(GOOD, hostile)
    assert not sentinel.exists()

    # A controlled mutation of our own generated literal must independently
    # fail the kernel check even when bypassing byte-level verification.
    changed = root / "WrongCutoff.lean"
    changed.write_bytes(source.replace(b"(Action.rollback 3)", b"(Action.rollback 5)"))
    assert changed.read_bytes() != source
    mismatch(GOOD, changed)
    result = run(1, "lake", "env", "lean", changed)
    assert "decide" in result.stdout and "false" in result.stdout, result
    print("Rejected source changes, mode swaps, byte drift, chain substitution and a false recovery")
