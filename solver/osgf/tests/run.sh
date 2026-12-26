#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
: "${EIGEN_INCLUDE:=/usr/include/eigen3}"
export OMP_NUM_THREADS=8 OMP_DYNAMIC=FALSE OPENBLAS_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for test in tests/control tests/kitti_check tests/bal_kernel tests/bal_feedback tests/kernel tests/galerkin tests/operator; do
  if [[ $test == tests/kernel && -z ${1:-} ]]; then continue; fi
  flags=(-O1)
  if [[ $test == tests/kernel ]]; then flags=(-O3); fi
  echo "Building $test ${flags[*]}"
  g++ "${flags[@]}" -march=native -ffp-contract=fast -std=c++20 -fopenmp -DNDEBUG -DEIGEN_DONT_PARALLELIZE -I"$EIGEN_INCLUDE" -Ikitti "$test.cpp" -o "$tmp/test"
  if [[ $test == tests/kernel ]]; then "$tmp/test" "$1"; else "$tmp/test";fi
done
