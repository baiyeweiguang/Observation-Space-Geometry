#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build
for pass in 1 2 3; do
    xelatex -no-shell-escape -interaction=nonstopmode -file-line-error \
        -halt-on-error -output-directory=build main.tex
done
if grep -E 'There were undefined references|There were multiply-defined labels|Rerun to get cross-references right|Missing character:|Overfull \\[hv]box' build/main.log; then
    echo "Inspect build/main.log" >&2
    exit 1
fi
cp build/main.pdf Observation-Space-Geometry.pdf
