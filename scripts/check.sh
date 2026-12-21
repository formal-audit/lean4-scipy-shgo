#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE

python3 scripts/verify.py --exact-only
python3 scripts/geometry.py | diff -u scripts/geometry.txt -
python3 scripts/box_values.py | diff -u scripts/box_values.txt -
python3 docs/figures/mesh.py | diff -u docs/figures/mesh.svg -
