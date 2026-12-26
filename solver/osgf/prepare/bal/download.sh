#!/usr/bin/env bash
set -euo pipefail
: "${1:?Usage: download.sh INPUT_DIR}"
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
cd "$1"
for graph in ladybug/1197-126327 dubrovnik/356-226730 venice/427-310384 venice/1778-993923; do
    name=${graph#*/}
    if [[ ! -s $name.bz2 ]]; then
        url="https://grail.cs.washington.edu/projects/bal/data/${graph%/*}/problem-$name-pre.txt.bz2"
        curl --max-time 150 --retry 2 -fsSL "$url" -o "$name.bz2.part"
        mv "$name.bz2.part" "$name.bz2"
    fi
    bzip2 -t "$name.bz2"
done
sha256sum --check "$here/input.sha256"
