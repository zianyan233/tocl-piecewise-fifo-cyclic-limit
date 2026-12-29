#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lean -j1 Key.lean
python3 -B check.py
