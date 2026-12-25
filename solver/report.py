"""Validate trace structure, recompute threshold crossings for the full trajectory."""
import csv, math, sys, json
from collections import defaultdict
from pathlib import Path
root=Path(sys.argv[1])
info=json.loads((root/'graph.json').read_text())
assert info['sha256']=='de21a2434e04d243889ee3eca72b67402d12d29bd8d525ae2acb8ef7fd9234c4'
reference=4.6371523906818926
methods='World Relative Frozen Pullback PullOnce PullTwice Chord PointFinish'.split()
names='order start final seconds cpu systems accepted trials reused setup assembly factor move correction won damped failed inner_stop rss_kib majflt switches minflt'.split()
rows={};traces=defaultdict(list);events=defaultdict(list)
for path in ('once.log','extra.log'):
    starts=[]
    for line in (root/path).read_text().splitlines():
        record,name,*v=line.split()
        if record=='graph':
            assert [int(name),int(v[0]),int(v[1]),int(v[2])]==[info[i] for i in ('poses','tracks','observations','max_length')]
            initial=float(v[-1])
            assert abs(initial-12.271558155436004)<1e-9
        elif record=='start':
            assert int(name)==1+len(starts) and v[0] not in rows
            starts.append(v[0])
        elif record=='event':
            assert name==starts[-1]
            events[name].append(list(map(float,v)))
        elif record=='step':
            a=list(map(float,v));h=traces[name]
            assert name==starts[-1] and a[0]==len(h)+1 and a[4]<=(h[-1][4] if h else initial)
            assert a[5]>(h[-1][5] if h else 0)
            if a[1]>(h[-1][1] if h else 0):
                assert a[4]==min(e[2] for e in events[name] if e[0]==a[0])
            h.append(a)
        elif record=='end':
            assert len(names)==len(v) and name==starts[-1] and name not in rows
            r=dict(zip(names,map(float,v)));rows[name]=r
            assert r['order']==len(starts) and r['start']==initial and r['final']==traces[name][-1][4]
            assert r['systems']==len(traces[name]) and r['seconds']>=traces[name][-1][5]
            assert r['reused']==sum(e[1]>0 for e in events[name])
            assert r['trials']==traces[name][-1][2]
        else:raise ValueError(line)
    assert set(starts)==set(methods[:-1] if path=='once.log' else methods[-1:])
assert set(rows)==set(methods)
cols='method run order hit_s setup_s hit_net_s x_hit_world x_hit_relative x_hit_net_world x_hit_net_relative hit_factors hit_global_rhs hit_trials total_s net_s x_total_world x_total_relative total_factors total_global_rhs total_trials final_SSE gap_ppm RMSE_px hit_0.1ppm_s hit_0.01ppm_s cpu_s'.split()
out=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
out.writerow(cols)
def hit(k,p=1):
    return next((a for a in traces[k] if a[4]<=reference*(1+p*1e-6)),[math.nan]*7)
def net(k):
    return hit(k)[5]-rows[k]['setup']
for k in methods:
    if k not in {"World","Relative","PullTwice","PointFinish"}: continue
    r=rows[k];h=hit(k);t=h[5];f=r['final']
    vals=[k,'followup' if k=='PointFinish' else 'main',int(r['order']),t,r['setup'],net(k),hit('World')[5]/t,hit('Relative')[5]/t,net('World')/net(k),net('Relative')/net(k),h[0],h[0]+h[3],h[2],r['seconds'],r['seconds']-r['setup'],rows['World']['seconds']/r['seconds'],rows['Relative']['seconds']/r['seconds'],r['systems'],r['systems']+r['reused'],r['trials'],f'{f:.15g}',f'{(f/reference-1)*1e6:.8g}',info['f']*math.sqrt(f/info['scalar_residuals']),hit(k,.1)[5],hit(k,.01)[5],r['cpu']]
    out.writerow([round(a,7) if isinstance(a,float) else a for a in vals])

