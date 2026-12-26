# Observation-Space Galerkin Flow (OSGF)

OSGF follows a straight path from a reference observation toward a target. It adjusts the forward speed when the fitted observation leaves the path, then uses a Galerkin solve to turn the requested observation change into a parameter update. The implementation has one controller and two bundle adjustment adapters.

## Shared controller

[control.hpp](control.hpp) has no camera or graph types. An adapter supplies the observation map $f$, target $y$, linearization $J$, reference state $x_0$ and a positive metric on the free coordinates. Form the two right-hand sides in the same chart,

$$
a=J^\top(y-f(x)), \qquad b=J^\top(y-f(x_0)).
$$

1. Call `osg::phase` with the Gram entries of $a,b$ and the upper bound on the remaining path fraction. The projected fraction $\tau$ lies between zero and that bound. The relative defect $d=\|a-\tau b\|/\|a\|$ gives the speed factor $\alpha=1-d/4$. The requested forcing is

   $$
   h=(a-\tau b)+\alpha\tau b = a + (\alpha-1)\tau b.
   $$

   The feedback term $a-\tau b$ has unit weight. When the reference direction is invisible, the controller uses $h=a$. Both adapters include the eliminated point terms in the Gram entries.

2. Call `osg::solve(h, A, M, verify, tol)` on the reduced problem. The callbacks `A(in,out)` and `M(in,out)` apply the symmetric positive definite system and a fixed positive inverse preconditioner. Each conjugate direction contributes its decrease in $q(u)=u^\top A u-2h^\top u$. The returned `gain` is their sum, `last` the final increment and `tail` the recomputed residual quadratic form $r^\top M r$. These gains depend on the requested forcing. Computing eigenvectors is unnecessary.

   The usual stopping test requires a small gain increment and a small residual. Near roundoff the residual can trigger verification directly. The solver recomputes the residual and calls `verify(x)` before accepting a nonzero solve. The common tolerance is $0.005(1+2d)$.

3. Evaluate a finite trial against the original sum of squared residuals (SSE). `osg::accept` requires finite positive actual and predicted decreases. `osg::refresh` requests a new reference on rejection or when their absolute difference exceeds one third of the predicted decrease.

[tests/operator.cpp](tests/operator.cpp) applies the same interface to nonlinear regression with Jacobian products and a diagonal preconditioner.

## What each adapter supplies

| | [KITTI](kitti/motion.cpp) | [BAL](bal/join.cpp) |
|---|---|---|
| Observations | Normalized left image coordinates and right horizontal coordinate with a calibrated stereo baseline | Pixel coordinates with unknown focal length and two radial distortion coefficients per camera |
| Coordinates | Consecutive relative poses and anchored inverse depth, with the first pose fixed | Camera poses, intrinsics and 3D points, with the root pose fixed |
| Linear system | Point elimination and a banded operator on pose increments | Damped point elimination and a block-whitened camera Schur complement |
| Preconditioner | Cholesky factors of overlapping windows. Each core conditions on up to four preceding edges | A hierarchy of camera aggregates built from co-visibility couplings and fixed geometric fields |
| Finite updates | Up to four corrections reuse the reference factors. If necessary the adapter rebuilds on active edges and their affected tracks | The adapter compares relative and world updates when the first prediction is poor. With trial cameras fixed, each eligible track gets one transported point correction, kept only if its SSE decreases |

KITTI uses a model estimate to stop corrections and can continue with local solves. BAL uses an outer iteration budget with adaptive damping. Both recompute full SSE at the returned state. The two objectives have different units, so compare times at a common SSE **within each graph**.

## Build and check

Use Linux, a C++20 compiler with OpenMP, Eigen 3.4, GNU Make, Bash and Python 3. The supplied build flags target the local CPU. Run these commands from this directory.

~~~sh
export EIGEN_INCLUDE=/usr/include/eigen3
make -j2
make test
~~~

The build produces `kitti/motion` and `bal/join`. The six synthetic tests check phase selection, Galerkin identities, nonlinear operator calls, stereo derivatives and window actions, BAL Schur elimination and point feedback. An optional seventh test compares the packed stereo assembly against a separate calculation on a prepared graph.

~~~sh
bash tests/run.sh prepare/kitti/data/04/graph.bin
~~~

## Prepare inputs

For KITTI follow [the stereo preparation instructions](prepare/kitti/DATA.md) from `prepare/kitti`. The output for each sequence is `data/SEQUENCE/graph.bin`. Keep the graph and its metadata together.

For BAL install NumPy and SciPy from [requirements.txt](prepare/kitti/requirements.txt). The download script needs `curl`, `bzip2` and `sha256sum`. It checks the four compressed [Bundle Adjustment in the Large](https://grail.cs.washington.edu/projects/bal/) problems against [input.sha256](prepare/bal/input.sha256). The converter builds a co-visibility tree and writes one binary graph and one JSON summary beside each archive.

~~~sh
bash prepare/bal/download.sh data/bal
python3 prepare/bal/prepare.py data/bal/*.bz2
~~~

## Solve and measure

~~~sh
python3 solve.py kitti prepare/kitti/data/00/graph.bin --out reconstruction.bin
python3 solve.py bal data/bal/1197-126327.bin --steps 8
python3 solve.py --help
~~~

The defaults use eight threads and a width of eight edges or cameras. KITTI uses `--eps 1e-6` for its stopping estimate. The reported BAL runs use eight steps for 356, 427 and 1197 cameras and six for 1778 cameras. The optional `--target-sse` enables an external stopping target. If the final verified SSE exceeds it, the program returns exit code 2 and retains the last accepted state. Without this option the solver reads no target.

| Adapter | Intermediate SSE and wall seconds | Final SSE and wall seconds | Clock starts |
|---|---|---|---|
| KITTI | `checkpoint` fields 3 and 5 | `final` fields 2 and 8 | After graph loading, initial loss evaluation and allocator trimming |
| BAL | `step` fields 3 and 4 | `end` fields 2 and 3 | After graph loading, before indexing and initial loss evaluation |

Field numbers start at one and include the record name. Both clocks include the full final objective evaluation and stop before solution export. An intermediate KITTI patch uses the exact change over affected tracks, subject to accumulation roundoff.

## Saved state

`--out` takes a new file path. [solution.hpp](solution.hpp) writes the eight bytes `OSGBA01\0` followed by little-endian values in this order.

| Type | Contents |
|---|---|
| 3 unsigned 32-bit integers | Adapter ID (1 for KITTI, 2 for BAL), camera count, point count |
| 2 doubles | Stereo baseline (zero for BAL), verified SSE |
| 15 doubles per camera | Row-major world-to-camera rotation, world center, $(f,k_1,k_2)$ or $(1,0,0)$ for calibrated stereo |
| 3 doubles per point | World coordinates in graph order |
