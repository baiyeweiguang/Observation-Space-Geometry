"""Summarize native returns and first recorded crossings of frozen costs."""
from pathlib import Path
from statistics import mean,stdev
from collections import defaultdict
import argparse,csv,json,math
parser=argparse.ArgumentParser()
parser.add_argument('out',type=Path)
parser.add_argument('--rounds',type=int,default=None)
args=parser.parse_args()
root=args.out
refs={x['seq']:x for x in csv.DictReader(open(Path(__file__).with_name('references.csv')))}
def write(name,rows):
    with (root/name).open('w',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
def sd(x):
    return stdev(x) if len(x)>1 else 0.
def read(p):
    seq,m,n,r=p.stem.split('-')
    graph=json.loads((root/(seq+'.json')).read_text())
    ref=refs.get(seq,{})
    match=ref.get('sha256')==graph['sha256']
    lines=[l.split() for l in p.read_text().splitlines() if l.strip()]
    a=lines[-1]
    if m=='World':
        assert a[0]=='end'
        cost,stop,cpu=map(float,a[4:7])
        pcg=rounds=tiles=largest=repair=0
        systems=int(a[7])
        stages=[(float(l[6]),float(l[7])) for l in lines if l[0]=='step']
    else:
        assert a[0]=='final' and int(a[5])==int(a[6])==0
        cost,stop,cpu=map(float,[a[1],a[7],a[9]])
        pcg=int(a[4]);systems=0
        rounds,tiles,largest=map(int,next(l for l in lines if l[0]=='work')[1:])
        stages=[(float(l[2]),float(l[4])) for l in lines if l[0]=='checkpoint']
        repair=sum(l[0]=='patch' for l in lines)
    assert stages and abs(stages[-1][0]-cost)<1.e-9 and math.isfinite(cost)
    def cross(k):
        return next((t for v,t in stages if match and v<=1.000001*float(ref[k])),math.nan)
    ppm=(cost/float(ref['best'])-1)*1e6 if match else math.nan
    return dict(seq=seq,method=m,threads=int(n),rep=int(r),poses=graph['poses'],tracks=graph['tracks'],
        obs=graph['observations'],sse=cost,rmse=graph['f']*math.sqrt(cost/(3*graph['observations'])),
        ppm=ppm,systems=systems,pcg=pcg,sweeps=rounds,tiles=tiles,max_edges=largest,patches=repair,
        stop_s=stop,world_s=cross('world'),best_s=cross('best'),cpu_s=cpu)
groups=defaultdict(list)
runs=[]
for p in sorted(root.glob('??-*-*-*.txt')):
    if args.rounds and int(p.stem.split('-')[-1])>=args.rounds:continue
    x=read(p)
    runs.append(x)
    groups[x['seq'],x['method'],x['threads']].append(x)
write('runs.csv',runs)
summary=[]
timing=['stop_s','world_s','best_s','cpu_s']
for key,rows in sorted(groups.items()):
    a={k:v for k,v in rows[0].items() if k not in timing+['rep']}
    for row in rows:assert all(row[k]==v or str(v)==str(row[k])=='nan' for k,v in a.items()),key
    a['repeats']=len(rows)
    for k in timing:
        values=[x[k] for x in rows]
        a[k]=mean(values)
        a[k+'_sd']=sd(values) if all(map(math.isfinite,values)) else math.nan
    summary.append(a)
write('summary.csv',summary)
for method,n in sorted({(x['method'],x['threads']) for x in runs}):
    rows=[x for x in runs if (x['method'],x['threads'])==(method,n)]
    keys={x['seq'] for x in rows}
    print(method,n,len(keys),len(rows))
    for k in timing[:3]:
        v=[sum(x[k] for x in rows if x['rep']==i) for i in sorted({x['rep'] for x in rows})]
        assert len(v)*len(keys)==len(rows),'incomplete rounds'
        print(k,'%.5f'%mean(v),'sd','%.4f'%sd(v) if all(map(math.isfinite,v)) else '-',*[round(x,3) for x in v])
