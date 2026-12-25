"""Paired thread experiments on frozen graphs. One process at a time."""
from pathlib import Path
import argparse,csv,os,hashlib,subprocess,random,json
p=argparse.ArgumentParser()
p.add_argument('--data',type=Path,required=True)
p.add_argument('--binary',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--repeat',type=int,default=3)
p.add_argument('--threads',type=int,nargs='+',default=[8,1])
p.add_argument('--seq',nargs='+',default=['%02d'%i for i in range(11)])
p.add_argument('--methods',nargs='+',default=['Zero','Local','Stress','World'])
p.add_argument('--world-single',action='store_true')
p.add_argument('--allow-new',action='store_true',help='Run changed graphs without using historical target values')
a=p.parse_args()
cores=sorted(os.sched_getaffinity(0))
assert len(cores)>=max(a.threads)
a.out.mkdir(exist_ok=True,parents=True)
refs={x['seq']:x for x in csv.DictReader(open(Path(__file__).with_name('references.csv')))}
for seq in a.seq:
    path=a.data/seq/'graph.bin'
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    if not a.allow_new and digest!=refs[seq]['sha256']: raise RuntimeError('graph mismatch '+seq)
    (a.out/(seq+'.json')).write_text(json.dumps(dict(json.loads(path.with_suffix('.json').read_text()),sha256=digest)))
rng=random.Random(61225)
for r in range(a.repeat):
    for seq in a.seq:
        jobs=[(n,m) for n in a.threads for m in a.methods if n>1 or m!='World' or a.world_single]
        rng.shuffle(jobs)
        for n,m in jobs:
            target=a.out/f'{seq}-{m}-{n}-{r}.txt'
            if target.exists():continue
            env=dict(os.environ,OMP_NUM_THREADS=str(n),OMP_DYNAMIC='FALSE',OMP_PLACES='threads',OMP_PROC_BIND='close',GOMP_SPINCOUNT='10000')
            cmd=[str(a.binary.resolve()),str(a.data/seq/'graph.bin'),'16','1e-6',m,'10','2']
            run=subprocess.run(cmd,env=env,preexec_fn=lambda:os.sched_setaffinity(0,cores[:n]),stdout=subprocess.PIPE,text=True,check=True)
            line=run.stdout.strip().splitlines()[-1]
            assert line.split()[0] in ('end','final')
            print(target.name,line,flush=True)
            target.write_text(run.stdout)
