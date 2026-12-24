#!/bin/bash
# Recheck trial results in place from an independent input extraction.
set -eu
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
M5_OUT="$(cd "${1:-$(dirname "$0")/raw}" && pwd -P)"
M5_WORK="$(mktemp -d "${TMPDIR:-/tmp}/vldb-check.XXXXXX")"
export M5_OUT M5_WORK
trap 'rm -rf -- "$M5_WORK"' EXIT
cd "$(dirname "$0")"
PYTHON="${PYTHON:-python3}"
"$PYTHON" -B - <<'PY'
from common import *
print('Input extraction',WORK)
with zipfile.ZipFile(SUP/'inputs/experiments.zip') as z:z.extractall(WORK)
PY
"$PYTHON" -u -B verify.py
