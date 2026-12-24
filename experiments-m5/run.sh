#!/bin/bash
# Use a fresh destination. Never overwrite an earlier timing series.
set -eu
if [ "$#" != 1 ]; then echo "usage: PYTHON=/path/to/python ./run.sh /new/directory" >&2;exit 2;fi
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
mkdir "$1"
M5_OUT="$(cd "$1" && pwd -P)"
M5_WORK="$(mktemp -d "${TMPDIR:-/tmp}/vldb-local.XXXXXX")"
export M5_OUT M5_WORK
echo "Workspace $M5_WORK"
cd "$(dirname "$0")"
PYTHON="${PYTHON:-python3}"
"$PYTHON" -B - <<'PY'
from common import *
with zipfile.ZipFile(SUP/'inputs/experiments.zip') as z:z.extractall(WORK)
init()
PY
for stage in supervise engine joint stress dense weekly confirm; do
    echo "Starting $stage"
    "$PYTHON" -u -B "$stage.py" > "$M5_OUT/$stage.log" 2>&1 || { tail -20 "$M5_OUT/$stage.log";exit 1; }
done
"$PYTHON" -B summarize.py
"$PYTHON" -B verify.py
"$PYTHON" -B report.py
