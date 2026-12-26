# Time to matched reprojection error

World is the archived world-coordinate bundle adjustment with point elimination and a direct camera solve (Eigen on KITTI and supernodal CHOLMOD on BAL). OSGF is Observation-Space Galerkin Flow with the standard Eigen implementation. These are historical measurements. The analysis launches neither solver.

| Graphs | World (s) | OSGF (s) | World / OSGF | Lower mean for OSGF |
|---|---:|---:|---:|---:|
| KITTI | 32.109 ± 0.412 | 4.474 ± 2.060 | 7.176 | 11 of 11 |
| BAL | 68.406 | 35.478 ± 3.751 | 1.928 | 3 of 4 |
| All | 100.515 | 39.953 ± 1.898 | 2.516 | 14 of 15 |

BAL 356 took 5.225 s for World and 6.293 s for OSGF. All 43 World runs and 45 OSGF runs reached their graph's threshold.

## Estimator

For each graph, multiply the recorded terminal World sum of squared residuals (SSE) by 1.000001. All World repetitions on a given graph have identical terminal SSE. For both solvers, select the first recorded event with SSE at or below that threshold. Use its cumulative wall time including earlier failed trials. There is no interpolation or extrapolation. This measures first passage in existing traces. The OSGF jobs ran without an external target.

Each graph contributes its arithmetic mean over repetitions. Totals sum the graph means. Speedup divides the World time by the OSGF time. A graph's SD is the sample standard deviation over runs. For a total, sum the times at each repetition index and take the sample SD of the three sums. The archive contains one World run for BAL 427. Its SD and World totals' SD for groups containing it are blank. The two batches have no paired timing design.

## Clocks and settings

Both datasets exclude the frontend, graph reads and state export. The timing boundaries differ by dataset.

| Graphs | Clock starts | World event | OSGF event |
|---|---|---|---|
| KITTI | After the first objective check | Completed outer `step` | Accepted `checkpoint` |
| BAL | Before graph indexing and the initial objective | `accept` | Accepted `step` |

KITTI uses three normalized stereo residuals per observation. World repeats its initial evaluation inside the clock. BAL uses two pixel residuals per observation. The budget was six outer steps for BAL 1778 and eight for each other BAL graph. OSGF used block width eight and a KITTI stopping tolerance of 1e-6. Native `stop_s` includes final SSE verification except for KITTI World. First passage excludes all subsequent work.

OSGF ran sequentially in three rounds on Linux x86-64, AMD EPYC 9V74, GCC 14.2, Eigen 3.4, double precision, `-O3 -march=native -ffp-contract=fast`. Each round shuffled BAL (seed 91401), then ran KITTI in sequence order. Eight OpenMP threads had close binding to logical CPUs 0–7, dynamic threading off, spin count 10000 and one BLAS thread. World used eight logical CPUs in an earlier batch. BAL World used eight OpenBLAS threads, spin count 5000 and no individual thread binding. Machine load, affinity and numerical libraries can affect these observed ratios. The experiment cannot isolate the effect of any one algorithmic component.

## Record checks

Run `python3 -B verify.py` in this directory with Python 3.11 or later. The standard library suffices to check the records and reproduce `summary.csv`. Use `--write` to regenerate that table. Read case IDs as strings, including the leading zeros.

- `graphs.csv` lists dimensions and SHA-256 digests. KITTI uses the stored graph. BAL records both the source archive and the prepared graph. The historical BAL input identity rests on the source digest, dimensions and initial SSE.
- `runs.csv` records initial and terminal SSE, elapsed stop time, log path and SHA-256. Repetition indices start at zero. OSGF execution order starts at one.
- `events.csv` preserves the raw printed SSE and wall seconds of all 596 eligible events, with one-based source line numbers. The join key is dataset, case, method and repetition. Step numbers use each solver's native convention.
- `reprojection.csv` gives independent checks of the third OSGF terminal state for each graph. External states, graphs and full logs are omitted. The optional checks below require those archives. The OSGF log directory includes its original `manifest.json`.

```sh
python3 -B verify.py --world /path/to/records --osgf /path/to/logs
python3 -B verify.py --graphs /path/to/input-root --states /path/to/states
```

The first command checks the log hashes, schedule and source lines. The second checks graph and state hashes, then uses NumPy to reproject the exported geometry in `<case>.bin`. On BAL it also evaluates the radial polynomial in nested form with long double precision. KITTI repeats the binary64 result in the extended columns.

All 15 reprojected endpoints pass. Fourteen binary64 SSE discrepancies are below 1e-9 in relative terms. BAL 1778 has a maximum absolute focal length of 3.62e11 and discrepancies of 2.86e-9 in binary64 and 3.05e-8 in extended precision. BAL allows signed depth and all four terminal states have some observations behind the camera. The independent checks cover endpoints only. Earlier crossing times rely on the logs. Matching reprojection error alone establishes no ground-truth pose or structure accuracy.
