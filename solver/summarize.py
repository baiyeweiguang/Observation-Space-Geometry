"""Reconstruct full-step diagnostics, hit times and stopping times from repeat.py logs."""
import argparse
import csv
import json
import math
from pathlib import Path
from statistics import mean, stdev, geometric_mean
from repeat import METHODS


def parse(path):
    steps, end = [], None
    run, position, method = path.stem.split('-')
    for line in path.read_text().splitlines():
        kind, name, *fields = line.split()
        if method != name or end is not None:
            raise ValueError(path)
        if kind == 'step':
            i, accepted, trials, rhs, sse, wall, cpu = map(float, fields)
            if not (i == len(steps)+1 and 0 <= sse < math.inf and wall > 0 and cpu > 0):
                raise ValueError(path)
            if steps and (steps[-1]['cost'] < sse or steps[-1]['s'] >= wall):
                raise ValueError(path)
            steps.append(dict(cost=sse, s=wall, cpu_s=cpu, systems=int(i), trials=int(trials),
                              accepted=int(accepted), rhs=int(rhs)))
        elif kind == 'end':
            end = list(map(float, fields))
        elif kind != 'event':
            raise ValueError(path)
    if not end or not steps or len(steps) != end[5] or end[2] != steps[-1]['cost'] or end[3] < steps[-1]['s']:
        raise ValueError(f'incomplete trace {path}')
    return dict(run=int(run), position=int(position), method=method, initial=end[1], final=end[2],
                full_s=end[3], full_cpu_s=end[4], full_systems=int(end[5]), steps=steps)


def process(directory):
    meta = json.loads((directory/'graph.json').read_text())
    seq, n = meta.get('sequence', '02'), meta['repeats']
    defect = {}
    for line in (directory/'diagnostic.log').read_text().splitlines():
        _, method, value, actual = line.split()
        defect[method] = float(value)
    trials = [parse(p) for p in sorted(directory.glob('*-*-*.log'))]
    for i in range(1,n+1):
        batch = [t for t in trials if t['run']==i]
        if sorted(t['method'] for t in batch)!=sorted(METHODS) or sorted(t['position'] for t in batch)!=[1,2,3,4]:
            raise ValueError(f'missing trial in {directory}, round {i}')
    if len(trials)!=4*n or len({t['initial'] for t in trials})!=1:
        raise ValueError(f'inconsistent runs in {directory}')
    world = min(t['final'] for t in trials if t['method']=='World')
    best = min(t['final'] for t in trials)
    def rmse(cost):
        return meta['f']*math.sqrt(cost/meta['scalar_residuals'])
    for t in trials:
        trace = t.pop('steps')
        t['seq']=seq
        t['first_px']=rmse(next(s['cost'] for s in trace if s['accepted']))
        t['final_px']=rmse(t['final'])
        for label, ref in [('world',world),('best',best)]:
            hit = next((s for s in trace if s['cost']<=ref*1.000001),{})
            for key in ['s','cpu_s','systems','cost']:
                t[label+'_'+key] = hit.get(key,math.nan)
    summary = []
    for m in METHODS:
        rows = [t for t in trials if t['method']==m]
        r = dict(seq=seq, method=m, repeats=n, poses=meta['poses'], tracks=meta['tracks'],
                 observations=meta['observations'], defect_world=defect['World'],
                 defect_relative=defect['Relative'], defect_ratio=defect['World']/defect['Relative'],
                 ref_world=world, ref_best=best)
        for k in ('world','best'):
            r[k+'_hits']=sum(math.isfinite(t[k+'_s']) for t in rows)
        for k in ['first_px','final_px','full_s','full_cpu_s','full_systems','world_s','world_cpu_s',
                  'world_systems','best_s','best_cpu_s','best_systems']:
            values = [t[k] for t in rows]
            r[k]=mean(values)
            if k.endswith('_s'):
                r[k+'_sd']=stdev(values) if all(map(math.isfinite,values)) else math.nan
        summary.append(r)
    for r in summary:
        for k in ('full','world','best'):
            r[k+'_speedup']=summary[0][k+'_s']/r[k+'_s']
        r['early_reduction_pct']=100*(1-r['first_px']/summary[0]['first_px'])
    return summary, trials


def write(filename, rows):
    with filename.open('w', newline='') as f:
        out = csv.DictWriter(f, fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)


def aggregate(summary):
    for group in ['all','excluding02']:
        rows = [r for r in summary if group=='all' or r['seq']!='02']
        base = {r['seq']:r for r in rows if r['method']=='World'}
        for m in METHODS:
            subset = [r for r in rows if r['method']==m]
            if not subset: continue
            for label in ['world','best','full']:
                k=label+'_s'
                ok=[r for r in subset if math.isfinite(r[label+'_speedup'])]
                if not ok: continue
                ratios=[r[label+'_speedup'] for r in ok]
                yield dict(group=group,method=m,criterion=label,paired=len(ok),total=len(subset),
                           wins=sum(x>1 for x in ratios), speedup_geomean=geometric_mean(ratios),
                           speedup_total=sum(base[r['seq']][k] for r in ok)/sum(r[k] for r in ok),
                           speedup_mean=mean(ratios),
                           cpu_speedup_total=sum(base[r['seq']][label+'_cpu_s'] for r in ok)/
                                             sum(r[label+'_cpu_s'] for r in ok),
                           all_early_mean_pct=mean(r['early_reduction_pct'] for r in subset))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('results',type=Path,help='directory containing a subdirectory per sequence')
    args=ap.parse_args()
    summary, runs = [], []
    for p in sorted(args.results.glob('*/graph.json')):
        s,t=process(p.parent)
        summary.extend(s)
        runs.extend(t)
    if not summary: ap.error('no traces')
    write(args.results/'runs.csv',runs)
    write(args.results/'summary.csv',summary)
    write(args.results/'aggregate.csv',list(aggregate(summary)))
