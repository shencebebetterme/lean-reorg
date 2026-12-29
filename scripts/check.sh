#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
python3 tests/replay.py
python3 tests/certificates.py
