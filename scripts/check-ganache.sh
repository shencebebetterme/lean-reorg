#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for name in before-revert fork-replay missing-backfill; do
  node scripts/capture.mjs "$name" | cmp - "examples/$name.json"
  echo "Ganache receipts, headers and scans match $name"
done
