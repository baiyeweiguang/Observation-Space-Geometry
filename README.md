# Observation-Space Geometry

[Preprint](Observation-Space-Geometry.pdf) · [LaTeX source](paper/main.tex) · [Lean 4 proofs](formal/) · [Theorem index](OSG-Proofs.md) · [Stereo experiments](solver/parallel/) · [All 330 trials](solver/parallel/runs.csv)

Observation-space geometry studies the image measurements that calibrated scenes can realize at positive depth. The paper derives the loss reduction along a moving projection, characterizes the information a subgraph must retain at its boundary, and bounds the energy recovered by spectral corrections. It then applies these results to relative bundle adjustment.

The 62-page preprint develops the main arguments through page 40. References and six technical appendices follow. To rebuild the paper with XeLaTeX, run `sh paper/build.sh` from the repository root. The output is `paper/Observation-Space-Geometry.pdf`.

## Lean 4

The [proof index](OSG-Proofs.md) maps 70 numbered results to their Lean declarations, including 41 results in the main text and 29 in the appendices. The [crosswalk](docs/trace.tsv) preserves earlier theorem numbers. The [declaration index](docs/theorems.tsv) gives source locations and recorded axiom dependencies for 4,110 theorems and lemmas, including intermediate results.

Run `python3 verify.py` to check statement hashes, page numbers, declaration names and archived axiom reports. For a Lean build with the pinned Lean and mathlib v4.26.0, run the following from the repository root with Elan installed.

```sh
cd formal
lake update
lake exe cache get
lake build Audit StereoAudit PathAudit FullAudit
```

[OSGPath](formal/OSGPath.lean) develops projection dynamics and spectral estimates. [OSGFull](formal/OSGFull.lean) collects the extended proofs. The [path](formal/PathAudit.lean) and [full](formal/FullAudit.lean) audit targets query their axiom dependencies. For an independent rebuild and comparison against the five saved reports, run `sh formal/check.sh` from the repository root after installing the dependencies.

[Integrated.lean](formal/Integrated.lean) covers a guarded step, [Loop.lean](formal/Integrated/Loop.lean) constructs the next scene, and [Rate.lean](formal/Integrated/Rate.lean) gives conditional local error bounds. [Audit.lean](formal/Audit.lean) imports the integrated and earlier proofs and requests axiom reports. The formal guarantees concern the real-valued model under the stated hypotheses. They do not certify the compiled program or its timing.

[StereoAudit.lean](formal/StereoAudit.lean) imports the five additional stereo modules and lists 47 axiom checks. These cover the stress factorization and action, polarization, energy comparisons and conditional bounds. See the statements for the exact hypotheses.

## Stereo bundle adjustment

OSG Zero is the primary solver in the 330-trial benchmark. It assembles a reduced matrix in relative motion coordinates, solves by block-preconditioned conjugate gradients and reuses the base operator for pullback corrections. Local and Stress replace PCG with overlapping windows. Stress also contracts the equilibrated edge forces to form its first correction. All three retain local matrix factorizations and avoid a global camera factorization.

The following timings refer to that benchmark. Section 15 of the preprint reports a separate comparison with spectral corrections.

On the fixed graphs for KITTI odometry 00–10, Zero reached a shared reprojection target in **3.158 s** across the eleven graphs at eight threads, compared with **28.988 s** for our world-coordinate Eigen implementation. This gives **9.18×** at the target. The ratio through automatic termination was **9.55×**. We selected one method by aggregate time and kept it across all graphs. These are solver times without image processing, graph loading or trajectory evaluation.

| Method | 1 thread, target | 4 threads, target | 8 threads, target | 8 threads, stop |
| --- | ---: | ---: | ---: | ---: |
| World | — | — | 28.988 s | 33.767 s |
| Zero | 11.777 s | 4.305 s | 3.158 s | 3.537 s |
| Local | 12.548 s | 4.392 s | 3.617 s | 4.110 s |
| Stress | 12.837 s | 5.736 s | 3.658 s | 5.302 s |

Each time is the mean of three complete rounds. [Per-sequence statistics](solver/parallel/summary.csv) include sample standard deviations and native termination costs. [Initial full-step defects](solver/parallel/defects.csv) compare a separate common direct tangent solve. No graph has been removed. World misses a second, stricter target on 01.

## Main experiment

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

### Reproduce the parallel experiment

The main target requires Linux, OpenMP, GNU Make, C++20 and Eigen 3.4. Set `EIGEN_INCLUDE` if the headers are outside `/usr/include/eigen3`. Use the graph preparation recipe below. Run from the checkout root with eight available logical CPUs. Use a new output directory for each build. The runner skips logs already present.

```sh
make -C solver parallel build/compare
python3 solver/parallel/run.py --binary solver/build/osg --data data --out trial --repeat 3
python3 solver/parallel/run.py --binary solver/build/osg --data data --out trial --repeat 3 --threads 4 --methods Zero Local Stress
python3 solver/parallel/report.py trial
for seq in 00 01 02 03 04 05 06 07 08 09 10; do
    echo "$seq"
    solver/build/compare data/$seq/graph.bin defect
done
```

For a single timed solve use `OMP_NUM_THREADS=8 solver/build/osg data/02/graph.bin 16 1e-6 Zero 10 2`. The arguments select core width, model tolerance, method, halo and sweep cap. Substitute `World`, `Local` or `Stress` for the other rows. The executable reports checkpoints and costs to standard output. The direct diagnostic compares the World and Relative unit predictors before halving. To recover the first accepted errors use `solver/build/compare data/02/graph.bin World` and repeat with `Relative`. Read the first accepted step and convert normalized SSE to pixels with `f * sqrt(sse / (3 * obs))`.

The driver verifies SHA-256 digests against [references.csv](solver/parallel/references.csv). The flag `--allow-new` admits changed graphs and disables comparisons to unmatched references. Rebuilding graphs with different frontend dependencies can change correspondences. For each graph the frozen World and best values come from previous solves, with no global optimality guarantee. The program never receives either objective target.

- `world_s` and `best_s` use the first recorded crossing of 1.000001 times the corresponding reference. Missing crossings are `nan`. World records each completed system and OSG records accepted changes. A round sums over all eleven graphs, with no averaging of ratios.
- `stop_s` covers solver setup through native termination. The OSG timer includes a full objective reevaluation. World recomputes its initial cost inside setup and validates its final cost outside the timer. `cpu_s` is process CPU time. The main timer uses a monotonic raw clock.
- `ppm` is the signed terminal excess over the frozen best value, multiplied by one million. `systems` counts World systems. `pcg`, `sweeps`, `tiles`, `max_edges` and `patches` count OSG iterations, window sweeps, local window factors, maximum factored width in edges and accepted regional updates.
- We used GNU C++ 14, Eigen 3.4, double precision and the supplied Makefile on AMD EPYC 9V74 virtual CPUs. The process CPU set was limited to the first requested logical CPUs. The host lacked core topology metadata, so physical core placement was unverified. The 1- and 8-thread jobs were shuffled together. We ran the 4-thread jobs separately. OpenMP parallelizes tracks, reprojection, window factors, window solves and block products. The World sparse LDLT and prefix reconstruction remain serial. Operating system scheduling and memory traffic affect the timings.

### Solver settings

All methods fix the first pose. World uses up to 40 systems with halving and damping. Zero uses relative residual tolerances 0.01 for the initial PCG solve, 0.04 for the first correction, 0.08 thereafter and 0.02 on active subsets. Local and Stress use the same tolerance parameters with a restricted-window residual proxy and at most two sweeps. Zero checks the model on every accepted correction. Local and Stress start that check on the second. The model uses 0.35 and 0.10 as unchecked estimates. A decrease ratio outside [0.65, 1.35], a failed proposal or four corrections can trigger a rebuild. Up to 40 regional attempts retain edges above a diagonal energy threshold of `1e-7 * cost / (poses - 1)` and their immediate neighbors. The full objective is checked on return. These tests are heuristic. The sufficient window inequalities in the paper are separate from the timed algorithm.

## Earlier direct solver and diagnostics

The earlier C++ solver uses Eigen for the projection Jacobian blocks, per-landmark LLT solves, Schur complement, sparse camera LDLT and the correction solves. The first pose is fixed. All methods use the same world-coordinate linearization, camera ordering, damping policy and backtracking. They differ in the finite update. The driver accepts consecutive stereo tracks with fixed intrinsics and a known baseline.

| Method | Update |
| --- | --- |
| World | World poses and Cartesian landmarks |
| Relative | Relative poses and anchored inverse depths |
| PullTwice | Relative update with up to two first-step pullback corrections |
| PointFinish | Relative update with one pullback correction and a point-only pass |

The implementation in [eigen_schur.hpp](solver/src/eigen_schur.hpp) caches the point blocks and point–camera products. It analyzes the camera sparsity pattern once per solve. Corrections reuse the numerical factorization of the base step. This trades memory for fewer passes over observations.

### Build and verify

Use Linux, GNU Make, a C++20 compiler and Eigen 3.4. The default include directory is `/usr/include/eigen3`. Set `EIGEN_INCLUDE` to the directory containing `Eigen/Core` if needed. The Eigen targets require no specific vector instruction set. The test compares the tangent maps, damped and undamped Schur steps, and two pullback corrections against dense finite differences.

```sh
make -C solver -j2 all
make -C solver test
```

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
- `world_s` is the first completed outer step with normalized squared reprojection error at most 1.000001 times the lowest World stopping cost on the same graph. This is the older single-threaded protocol. `best_s` uses the lowest cost across all tested methods as a sensitivity check. Missing crossings are marked `nan`. No global optimum is assumed.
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
