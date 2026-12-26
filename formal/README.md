> This guide describes the earlier solver and proof corpus. Use the root README and OSG-Proofs.md for the full release and the statement-by-statement index.
# Lean 4 proof guide

All paths below are relative to `formal/`. These modules describe an ideal mathematical solver over the reals. The solver uses mathlib's matrix inverse. It is noncomputable. The C++ and NumPy programs are independent implementations, with separate tests.

## Build paths

Use the pinned toolchain `leanprover/lean4:v4.26.0` and mathlib `v4.26.0`. A normal connected build starts with `lake update` and `lake exe cache get`. Without a network, a locally installed copy of these exact dependencies suffices. In a configured mathlib environment, capture the output of `lake env printenv LEAN_PATH` with absolute paths and supply it via `MATHLIB_LEAN_PATH`. Use a matching `lean` executable on PATH.

```sh
python3 rebuild.py Integrated
sh check.sh
```

The first command checks only the end-to-end solver and its dependency closure. The second builds the complete project, including the earlier libraries, in a fresh empty folder. It invokes `lean -j2 -DwarningAsError=true` for each reachable file after its dependencies. Set `JOBS=1` to reduce simultaneous compiler jobs. The reports from `History.lean` and `Audit.lean` are compared bytewise to `../evidence/prior-axioms.txt` and `../evidence/core-axioms.txt`. The final script checks the exposed declarations, source-line mapping and standard axiom whitelist. The recorded clean build used a local prebuilt mathlib matching the pin.

An incremental checkout for development can use `python3 rebuild.py Integrated --work .scratch`. Do not use an incremental build as the clean release check. For a fresh release run `sh check.sh`. All driver scripts use only Python's standard library and a POSIX shell.

## Read the result first

The public import is `import Integrated`. Names below are relative to `OSGProof`.

| Declaration | Result | Additional assumptions |
| --- | --- | --- |
| `Scene.certifiedBA` in Integrated.lean | Direct residual, true chart Jacobian, linear optimum, exact derivative of the corrected objective, visibility, reprojected energy and sufficient-budget descent | Compatible edge routes, orthogonal input matrices, positive anchor and observation depths, regular base design. Linear optimality of the optional point pass uses its own point rank condition |
| `Scene.certifiedRun` in Integrated/Loop.lean | Recursive matrices, centers and landmarks for every step count. Readiness and nonincreasing projection loss for the generated sequence | `Scene.Ready` at the initial state, including an observed anchor for every point |
| `Scene.advance_strict` | A regular nonstationary input has strict descent for every sufficiently large dyadic budget and every correction budget and flag | Readiness, base rank, nonzero gradient |
| `Scene.run_rate` | A uniform geometric bound on value error and limit along the generated trajectory | Lower bound, regular systems, feasible full predictors, uniform projected progress and small nonlinear defects |
| `Model.chord_order` in Integrated/Rate.lean | Cubic and quartic estimates after two and three unguarded chord applications and convergence for the fixed chart | Stationary point, differentiability and a derivative bound in the Lean product norm on a closed ball |

`Scene.run` starts with the supplied scene. Each step constructs one global predictor, a guarded refinement in the base chart and an optional guarded point proposal. It recovers the matrix of every camera from a distance-preserving map in a common root gauge. The theorem about supplied decodes, `Scene.decoded_run`, is also available to check other reconstruction policies. The constructive proof in `Loop` no longer needs a hypothesis that each intermediate scene was decoded correctly.

## What is inside

- `Integrated/Schur.lean` builds the block inverse actions, normal equations and optimality identity. `Derivative` constructs coefficient rows carrying their own scalar directional derivative proofs.
- `Stereo` compiles a pose/point scene, anchors, paths and stereo residuals. `Physical` identifies the starting residual with the direct world projection. `Freeze` defines the conditional point chart.
- `Descent` proves a neighborhood of strict decrease and the eventual dyadic result. `Algorithm` proves finite guard and refinement properties. `EndToEnd` connects these statements to the solve.
- `Rigid` proves the Cayley norm and inverse laws. `Decode` proves the correctness of any decoder satisfying the frame and landmark relations. `World` constructs a path decoder. `Loop` turns it into a new concrete input using polarization and coordinates.
- `Convergence` and `Rate` use scalar comparison results from the historical `Curvature` module. `Corpus` imports all older kits. `History` and `Audit` are audit commands rather than mathematical lemmas.

## Reading the hypotheses

A pose is `Option I`. The distinguished `none` pose has zero increment. An observation path has destination indices and a Boolean selecting reverse travel. With `T` mapping each pose to its list of root edges, a forward leg requires the destination route to append the directed edge. A backward leg removes the same last edge. Every consecutively indexed trajectory can use its prefix from the first pose. Extra observations on that trajectory may traverse longer routes.

The formal input assumes orthogonality and uses a real baseline. Use proper rotations and a positive baseline for calibrated stereo. Determinant sign is not a formal conclusion of the distance argument. If a point has no anchor observation, the one-step theorem still covers its observed pixels under the input assumptions, but the recurrence requires the stronger coverage property. The mathematical guards use strict positive depth. Floating-point cutoffs, orthonormalization, damping, bounded iterations, frontend matching, memory safety and compiled-program equivalence remain outside the Lean proof. A nonincreasing loss alone establishes neither global optimality nor uniqueness.

## Extending the proof

Add a new analytic row by defining its numerator and denominator as `Term` expressions with proofs of line derivatives. Extend the visibility condition if the new model requires more than positive depth. Prove the physical starting identity, the zero point-displacement identity after freezing, and agreement of the returned projections. Retain the real Schur solver for a squared residual model with the same block structure. Changing the objective can require new normal-equation and derivative arguments.

The register in `../docs/theorems.tsv` is generated from source locations and exact reports. For a new published theorem add its fully qualified `#print axioms` command to Audit.lean. Update the expected counts in index.py, examine the new Lean output, then update the report and regenerate the TSV with `python3 index.py --write`. An allowed axiom list is a check on dependencies. Read the theorem type for its full mathematical content.
