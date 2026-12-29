#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
python3 tests/replay.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/reorg --certificate "$tmp/Fork.lean" examples/fork-replay.json
lake env lean "$tmp/Fork.lean"
# Editing the certified rollback boundary should leave a ghost log and break the proof.
sed 's/Action.rollback 3/Action.rollback 5/' "$tmp/Fork.lean" > "$tmp/Broken.lean"
if lake env lean "$tmp/Broken.lean" >"$tmp/log" 2>&1; then
  echo 'tampered certificate accepted' >&2
  exit 1
fi
grep -q 'decide' "$tmp/log"
