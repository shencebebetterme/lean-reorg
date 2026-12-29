#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for name in before-revert fork-replay missing-backfill; do
  node scripts/capture.mjs "$name" | cmp - "examples/$name.json"
  echo "Ganache receipts, headers and scans match $name"
done

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
node scripts/capture-receipts.mjs "$scratch/windows"
for name in window narrow collision stale omission; do
  cmp "$scratch/windows/receipt-$name.json" "examples/receipt-$name.json"
  echo "Ganache receipt window matches receipt-$name"
done
