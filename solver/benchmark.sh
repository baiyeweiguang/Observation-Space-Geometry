#!/bin/sh
# One full-sequence timing pass with the two original timing drivers.
set -eu
if [ "$#" -ne 2 ]; then
    echo "usage: $0 GRAPH_DIRECTORY CPU_NUMBER" >&2
    exit 2
fi
data=$(cd "$1" && pwd)
core="$2"
here=$(cd "$(dirname "$0")" && pwd)
f="$data/graph.bin"
test -r "$data/graph.json"
echo "de21a2434e04d243889ee3eca72b67402d12d29bd8d525ae2acb8ef7fd9234c4  $f" | sha256sum --quiet -c -
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
make -s -C "$here" all
trial=$(mktemp -d ./trial.XXXXXX)
echo "Saving traces in $trial" >&2
cp "$data/graph.json" "$trial/"
taskset -c "$core" "$here/build/single" "$f" >"$trial/once.log"
taskset -c "$core" "$here/build/finish" "$f" >"$trial/extra.log"
python3 "$here/report.py" "$trial" >"$trial/summary.tsv"
cat "$trial/summary.tsv"
