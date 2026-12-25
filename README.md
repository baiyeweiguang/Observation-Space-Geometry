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

## Main stereo experiment

The fixed KITTI odometry sequence 02 graph contains 4,661 poses, 1,587,795 points and 5,238,794 stereo observations. The first pose, intrinsics and baseline are fixed. The objective is squared normalized reprojection error on consecutive tracks.

Build from the repository root on Linux with GNU Make, a C++20 compiler and an AVX-512F CPU. The original run used GCC 14.2, double precision and one AMD EPYC 9V74 core. The input builder uses Python, NumPy, SciPy and OpenCV.

```sh
make -C solver -j2 all
```

Place the [KITTI grayscale odometry and calibration archives](https://www.cvlibs.net/datasets/kitti/eval_odometry.php) at `data/gray.zip` and `data/calib.zip` with their original internal paths. Use a fresh data directory. If the graph and metadata are already available, skip input construction.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 solver/frontend.py data 4661 7
python3 solver/motion.py data 7
python3 solver/link.py data
```

Run the main comparison with a CPU number allowed on the machine. The wrapper verifies the input against the paper's graph digest and writes the traces and four primary rows to a new trial directory. It retains the original seeded execution order, including the internal controls and the separate PointFinish run.

```sh
sh solver/benchmark.sh data 3
```

| Method | Finite update | Camera factorizations to target in the paper |
| --- | --- | ---: |
| World | World poses and Cartesian landmarks | 7 |
| Relative | Relative poses and anchored inverse depth | 2 |
| PullTwice | Two first-step pullback corrections | 1 |
| PointFinish | One pullback correction and a point-only pass | 1 |

The first target is a completed outer step at or below 4.637157027834283. The reference cost was measured on this graph. PointFinish was an exploratory follow-up. The paper reports one run per method. Rebuilding the input with other library versions can change the graph and invalidate this target.

For a single solve, including a graph with a different digest, supply a new output path.

```sh
solver/build/fit data/graph.bin PointFinish result.bin
```

The input and output share the same packed little-endian format. The three 32-bit counts give poses, points and observations. They are followed by a binary64 baseline, twelve binary64 values per pose (row-major world-to-camera rotation and center), two 32-bit integers per track (zero-based start and length), three binary64 world coordinates per point and three binary64 normalized measurements per observation (left horizontal, left vertical and right horizontal), ordered by track then pose. Use trusted input files.
