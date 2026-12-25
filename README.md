# Observation-Space Geometry

[Read the preprint (PDF)](Observation-Space-Geometry.pdf) · [Lean 4 proofs](formal/) · [Main experiment](solver/)

Observation-space geometry (OSG) studies the image measurements a calibrated scene can realize at positive depth. The preprint develops local constraints on these measurements, characterizes the information that must be retained when regions are joined and derives error bounds for finite camera motion.

We apply OSG to bundle adjustment. The solver computes a sparse world-coordinate direction, then updates relative poses and landmark coordinates in a moving anchor frame. Corrections can reuse the camera factorization.

## Lean 4

Use Lean and mathlib v4.26.0. With Elan installed, run the following in a fresh checkout.

```sh
cd formal
lake update
lake exe cache get
lake build Audit
```

[Integrated.lean](formal/Integrated.lean) covers a guarded step, [Loop.lean](formal/Integrated/Loop.lean) constructs the next scene, and [Rate.lean](formal/Integrated/Rate.lean) gives conditional local error bounds. [Audit.lean](formal/Audit.lean) imports the current and earlier proofs and requests axiom reports. The formal guarantees concern the real-valued model under the stated hypotheses. They do not certify the compiled program or its timing.

## Stereo bundle adjustment with Eigen

The default C++ solver uses Eigen for the projection Jacobian blocks, per-landmark LLT solves, Schur complement, sparse camera LDLT and the correction solves. The first pose is fixed. All methods use the same world-coordinate linearization, camera ordering, damping policy and backtracking. They differ in the finite update. The driver accepts consecutive stereo tracks with fixed intrinsics and a known baseline.

| Method | Update |
| --- | --- |
| World | World poses and Cartesian landmarks |
| Relative | Relative poses and anchored inverse depths |
| PullTwice | Relative update with up to two first-step pullback corrections |
| PointFinish | Relative update with one pullback correction and a point-only pass |

The implementation in [eigen_schur.hpp](solver/src/eigen_schur.hpp) caches the point blocks and point–camera products. It analyzes the camera sparsity pattern once per solve. Corrections reuse the numerical factorization of the base step. This trades memory for fewer passes over observations. The original [preprint implementation](https://github.com/baiyeweiguang/Observation-Space-Geometry/tree/a7a6bdf0da0d1ab6634f42a564e4652bdcdf05c7/solver) used specialized kernels. Its single-run timings in the PDF belong to that revision.

### Build and verify

Use Linux, GNU Make, a C++20 compiler and Eigen 3.4. The default include directory is `/usr/include/eigen3`. Set `EIGEN_INCLUDE` to the directory containing `Eigen/Core` if needed. The Eigen targets require no specific vector instruction set. The test compares the tangent maps, damped and undamped Schur steps, and two pullback corrections against dense finite differences.

```sh
make -C solver -j2 all
make -C solver test
```

### Prepare the graphs

Use Python 3.11 or newer with NumPy, SciPy and OpenCV. Place the [KITTI grayscale odometry and calibration archives](https://www.cvlibs.net/datasets/kitti/eval_odometry.php) at `data/gray.zip` and `data/calib.zip` with the original internal paths. Start with a fresh directory per sequence. The frontend caches intermediate files by frame index. The sequence marker `seq` defaults to 02 when absent. To build just one sequence, change the loop list.

```sh
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for seq in 00 01 02 03 04 05 06 07 08 09 10; do
    d="data/$seq"
    mkdir "$d"
    printf '%s\n' "$seq" > "$d/seq"
    ln -s ../gray.zip "$d/gray.zip"
    ln -s ../calib.zip "$d/calib.zip"
    python3 solver/frontend.py "$d"
    python3 solver/motion.py "$d"
    python3 solver/link.py "$d"
done
```

The frontend reads the timestamps and calibration of each sequence. It estimates motion from stereo features without ground truth or loop closures. If a frame pair has too few association candidates, it retries with a wider search gate. If EPnP fails to yield a valid link, it tries AP3P and then a longer EPnP consensus search. The final geometric checks remain the same. Each method starts from the identical graph for that sequence.

### Repeat and summarize

Use a CPU number allowed by the host. Each repetition runs all four methods in fresh, single-threaded processes. Every four repetitions balance both run position and the immediately preceding method. An untimed full-step diagnostic runs first. The timer includes solver setup, assembly, factorization, backtracking and corrections. It excludes image processing, graph loading and result serialization.

```sh
set -eu
cpu=0
for seq in 00 01 02 03 04 05 06 07 08 09 10; do
    python3 solver/repeat.py "data/$seq" "trial/$seq" "$cpu" --repeats 4
done
python3 solver/summarize.py trial
```

- `runs.csv` records each trial. `summary.csv` gives arithmetic means and sample standard deviations by sequence and method. Each speedup divides the World mean by the method mean.
- `world_s` is the first completed outer step with normalized squared reprojection error at most 1.000001 times the lowest World stopping cost on the same graph. This reproduces the preprint's 1 ppm tolerance on 02. `best_s` uses the lowest cost across all tested methods as a sensitivity check. Missing crossings are marked `nan`. No global optimum is assumed.
- `full_s` measures the solve through its own stopping rule, including the final convergence check. The default threshold is a relative improvement of at most 1e-7, with a cap of 40 linear systems. The CPU-time columns complement wall times.
- `aggregate.csv` reports the geometric mean of per-sequence speedups and the ratio of summed mean times. Only fully paired crossings enter each ratio. The file also reports the paired count and a separate group excluding 02.
- The defect compares the nonlinear reprojection residual with its linear prediction at unit step before backtracking. For the early RMSE comparison use World and Relative, each at its first accepted step before any correction. Pixel RMSE uses all three scalar coordinates of a stereo observation. Absolute trajectory accuracy requires a separate evaluation.

The original graph for sequence 02 has 4,661 poses, 1,587,795 points and 5,238,794 observations. The command `sh solver/benchmark.sh data/02 3` runs the older single-pass protocol with the current backend and checks the original graph digest. Different frontend library versions can change that digest.

### Optimize one graph

For a single solve, including a graph with a different digest, supply a new output path.

```sh
solver/build/fit data/02/graph.bin PointFinish result.bin
```

The input and output share the same packed little-endian format. The three 32-bit counts give poses, points and observations. They are followed by a binary64 baseline, twelve binary64 values per pose (row-major world-to-camera rotation and center), two 32-bit integers per track (zero-based start and length), three binary64 world coordinates per point and three binary64 normalized measurements per observation (left horizontal, left vertical and right horizontal), ordered by track then pose. Use trusted input files.
