# Observation-Space Geometry

[Paper](Observation-Space-Geometry.pdf) · [LaTeX](paper/main.tex) · [OSGF solver](solver/osgf/) · [Lean proofs](formal/) · [Proof index](OSG-Proofs.md) · [Timing records](evidence/osgf/)

Observation-Space Geometry studies which measurements a scene can realize and how a reconstruction moves when those measurements change. The paper develops positive-depth realizability, projection dynamics, boundary costs, and the target-dependent energy of a reduced reconstruction problem. Its final part derives **Observation-Space Galerkin Flow (OSGF)** and evaluates it against conventional world-coordinate bundle adjustment (World).

## From a target path to an update

Section 14 derives one forcing from the target velocity and the stationarity error. Two covectors and three inner products determine how far the target should advance. Point elimination preserves the forcing and separates private and shared energy. Each conjugate direction accounts for a measurable share of the shared gain. A finite step still has to lower the original reprojection error.

The [controller](solver/osgf/control.hpp) implements the common phase, gain, residual and acceptance rules. The [ordered stereo](solver/osgf/kitti/) and [general camera](solver/osgf/bal/) adapters supply different coordinates, preconditioners and model refresh actions. The [build instructions](solver/osgf/README.md) include graph preparation, numerical tests and log formats. With Eigen, GCC, Python 3 and OpenMP available, run the following in the checkout.

~~~sh
cd solver/osgf
export EIGEN_INCLUDE=/usr/include/eigen3
make -j2
make test
python3 solve.py kitti /path/to/graph.bin
python3 solve.py bal /path/to/graph.bin --steps 8
~~~

## Time to matched reprojection error

For each graph we use the first accepted state at or below 1.000001 times the archived World terminal sum of squared errors. The table sums the mean backend wall times in seconds. The ratio divides those sums. It measures time to the objective threshold, with no claim about ground-truth scene accuracy.

| Graphs | World (s) | OSGF (s) | Ratio | Faster with OSGF |
|---|---:|---:|---:|---:|
| KITTI 00–10 | 32.109 | 4.474 | 7.18× | 11 / 11 |
| BAL | 68.406 | 35.478 | 1.93× | 3 / 4 |

All archived runs reached the thresholds. On Dubrovnik 356, World averaged 5.225 s and OSGF 6.293 s. The measurements come from separate batches with different thread settings. Venice 427 has only one World run. The [protocol](evidence/osgf/README.md) describes the clocks, dispersion and independent endpoint checks. The [per-graph data](evidence/osgf/summary.csv) use the standard Eigen implementation. The released C++ sources reorganize the timed code and retain its shared controller. The table uses recorded times without rerunning either method.

## Paper and proofs

The 63-page preprint develops the argument through page 41, followed by the bibliography and technical appendices A–F. With XeLaTeX installed, run the following at the repository root.

~~~sh
sh paper/build.sh
python3 verify.py
python3 -B evidence/osgf/verify.py
~~~

The first command writes the rebuilt PDF under the paper directory. The other commands check the archived theorem mapping and reproduce the timing statistics without running the solvers. The previous experimental sources and their [original instructions](https://github.com/baiyeweiguang/Observation-Space-Geometry/tree/8c45954a54461e1f2a76951cd2a6c5bcfc4b62e2) remain available separately.

The [coverage table](docs/coverage.tsv) maps 44 main-text results and 29 appendix results to the [4,121 indexed Lean declarations](docs/theorems.tsv). [OSGF.lean](formal/OSGF.lean) adds the progress inequality, descent pairing, one-direction gain and optimality on a finite conjugate subspace. These are exact mathematical statements with explicit hypotheses. The conjugacy of the supplied family is an assumption. The proof scope excludes floating-point code and timings.

For the Lean 4.26.0 toolchain and matching mathlib, see the [build and audit guide](formal/README.md) and the [independent dependency checks](checks/README.md). The release reused compiled dependencies for unchanged sources and checked the new proofs and all indexed axiom sets. The original 70 statement bodies and their proof mappings are preserved.
