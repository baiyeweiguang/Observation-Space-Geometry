"""Rebuild first-passage results from the archived events. Requires Python 3.11+."""
import argparse
import csv
import hashlib
import json
import math
import statistics
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = {"KITTI": [f"{i:02}" for i in range(11)], "BAL": ["356", "1197", "1778", "427"]}
METHODS = ("World", "OSGF")


def rows(name):
    with (HERE / f"{name}.csv").open(newline="") as f:
        return list(csv.DictReader(f))


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def check_log(path, run, events):
    assert digest(path) == run["sha256"], path
    lines = [line.split() for line in path.read_text().splitlines()]
    first, last = lines[0], lines[-1]
    world = run["method"] == "World"
    if run["dataset"] == "KITTI":
        tag, i, j, k = ("step", 2, 6, 7) if world else ("checkpoint", 1, 2, 4)
        initial = first[1]
        final, stop = last[4:6] if world else (last[1], last[7])
    else:
        tag, i, j, k = ("accept" if world else "step"), 1, 2, 3
        initial, final, stop = first[5], last[1], last[2]
    assert (initial, final, stop) == (run["initial_sse"], run["final_sse"], run["stop_s"]), path
    trace = [(str(n), a[i], a[j], a[k]) for n, a in enumerate(lines, 1)
             if a[0] == tag and not (run["dataset"] == "BAL" and not world and a[5] == "R")]
    assert trace == [(e["line"], e["step"], e["sse"], e["wall_s"]) for e in events], path


def collect(args):
    graphs = rows("graphs")
    assert [(g["dataset"], g["case"]) for g in graphs] == [(d, c) for d in CASES for c in CASES[d]]
    for g in graphs:
        for key in ("source_sha256", "binary_sha256"):
            assert len(bytes.fromhex(g[key])) == 32
        if args.graphs:
            p = args.graphs / g["path"]
            assert p.stat().st_size == int(g["bytes"]) and digest(p) == g["binary_sha256"], p
            if (args.graphs / g["source"]).is_file() and g["source"] != g["path"]:
                assert digest(args.graphs / g["source"]) == g["source_sha256"]
    index = lambda r: (r["case"], r["method"], int(r["rep"]))
    run_rows, event_rows = rows("runs"), rows("events")
    runs = {index(r): r for r in run_rows}
    events = defaultdict(list)
    for e in event_rows:
        events[index(e)].append(e)
    assert len(run_rows) == len(runs) == 88 and len(event_rows) == 596
    assert set(runs) == set(events)
    assert sorted(int(r["order"]) for r in runs.values() if r["method"] == "OSGF") == list(range(1, 46))
    if args.osgf:
        manifest = args.osgf / "manifest.json"
        assert digest(manifest) == "1741a13da2c0dd650bb97f24c95cd1d876dc4ff31a6d7720d6636b1f57f3e268"
        meta = json.loads(manifest.read_text())
        assert meta["inputs"] == {g["path"]: g["binary_sha256"] for g in graphs}
        assert [j["file"] for j in meta["schedule"]] == [
            r["source"] for r in sorted(run_rows, key=lambda r: int(r["order"] or 0)) if r["order"]]
    hits, steps, final = {}, {}, {}
    for g in graphs:
        c = g["case"]
        initial = float(runs[c, "World", 0]["initial_sse"])
        target = 1.000001 * float(runs[c, "World", 0]["final_sse"])
        for m in METHODS:
            hits[c, m] = []
            final[c, m] = float(runs[c, m, 0]["final_sse"])
            for rep in range(1 if (c, m) == ("427", "World") else 3):
                key = (c, m, rep)
                r, trace = runs[key], events[key]
                assert len(bytes.fromhex(r["sha256"])) == 32
                assert r["dataset"] == g["dataset"] and len(trace) == int(r["events"]), key
                assert math.isclose(initial, float(r["initial_sse"]), rel_tol=1e-10) and initial > target
                assert final[c, m] == float(r["final_sse"])
                line, step, wall, sse = 0, 0, 0, float(r["initial_sse"])
                for n, e in enumerate(trace, 1):
                    assert e["dataset"] == g["dataset"] and int(e["event"]) == n
                    assert int(e["line"]) > line and int(e["step"]) > step, key
                    assert float(e["wall_s"]) > wall and 0 < float(e["sse"]) <= sse, key
                    line, step, wall, sse = int(e["line"]), int(e["step"]), float(e["wall_s"]), float(e["sse"])
                assert wall <= float(r["stop_s"]) and math.isclose(sse, final[c, m], rel_tol=1e-11)
                directory = args.world if m == "World" else args.osgf
                if directory:
                    check_log(directory / r["source"], r, trace)
                first = next((e for e in trace if float(e["sse"]) <= target), None)
                assert first is not None, key
                assert steps.setdefault((c, m), first["step"]) == first["step"]
                hits[c, m].append(float(first["wall_s"]))
    checks = rows("reprojection")
    assert len(checks) == len(graphs)
    for g, x in zip(graphs, checks):
        c = g["case"]
        assert (x["dataset"], x["case"], x["rep"]) == (g["dataset"], c, "2")
        assert len(bytes.fromhex(x["solution_sha256"])) == 32
        reported = float(x["reported_sse"])
        assert math.isclose(reported, final[c, "OSGF"], rel_tol=1e-12)
        assert float(x["rotation_error"]) < 1e-9 and (g["dataset"] == "BAL" or int(x["nonfront_observations"]) == 0)
        for field, err in (("recomputed_sse", "relative_error"), ("extended_sse", "extended_rel")):
            value = float(x[field])
            assert 0 < value <= 1.000001 * final[c, "World"]
            assert math.isclose(abs(value - reported) / reported, float(x[err]), abs_tol=3e-16)
        if args.states:
            from project import reproject
            path = args.states / (c + ".bin")
            assert digest(path) == x["solution_sha256"]
            reproject(args.graphs / g["path"], path, g, x, 1.000001 * final[c, "World"])
    return hits, steps, final


def summarize(hits, steps, final):
    def row(dataset, group):
        case = group[0] if len(group) == 1 else "Total"
        out = dict(dataset=dataset, case=case)
        if case != "Total":
            out.update(world_final_sse=final[case, "World"], target_sse=1.000001 * final[case, "World"],
                       osgf_final_sse=final[case, "OSGF"])
        means = []
        for m in METHODS:
            samples = [hits[c, m] for c in group]
            mean = math.fsum(statistics.mean(v) for v in samples)
            means.append(mean)
            rounds = [math.fsum(v) for v in zip(*samples)] if all(len(v) == 3 for v in samples) else []
            prefix = m.lower()
            out[prefix + "_step"] = steps.get((case, m), "")
            out[prefix + "_runs"] = sum(map(len, samples))
            out[prefix + "_s"] = f"{mean:.10f}"
            out[prefix + "_sd_s"] = f"{statistics.stdev(rounds):.10f}" if rounds else ""
        out["speedup"] = f"{means[0] / means[1]:.10f}"
        return out
    for d, cases in CASES.items():
        for c in cases:
            yield row(d, [c])
        yield row(d, cases)
    yield row("All", sum(CASES.values(), []))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("world", "osgf", "graphs", "states"):
        ap.add_argument("--" + name, type=Path, metavar="DIR")
    ap.add_argument("--write", action="store_true", help="regenerate summary.csv")
    args = ap.parse_args()
    if args.states and not args.graphs:
        ap.error("--states requires --graphs")
    results = list(summarize(*collect(args)))
    if args.write:
        with (HERE / "summary.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, list(results[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(results)
    assert rows("summary") == [{k: str(r.get(k, "")) for k in results[0]} for r in results]
    print("Verified 15 graphs, 88 runs, 596 timing events and 15 endpoint records.")
    for r in results:
        print(f"{r['dataset']:6} {r['case']:5}  World {r['world_s']} s  OSGF {r['osgf_s']} s  {r['speedup']}x")
