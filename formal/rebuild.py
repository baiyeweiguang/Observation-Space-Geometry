"""Compile local Lean files in dependency order with an external mathlib path.
Does not fetch packages. The optional --work directory is a local artifact cache.
"""
import concurrent.futures as cf
import sys, os, re, pathlib, subprocess, argparse, tempfile, time, json
from pathlib import Path
os.chdir(Path(__file__).parent)
p=argparse.ArgumentParser()
p.add_argument('target',nargs='?',default='Audit')
p.add_argument('--jobs',type=int,default=2)
p.add_argument('--work')
opts=p.parse_args()
tmp=tempfile.TemporaryDirectory() if not opts.work else None
b=Path(opts.work or tmp.name).absolute()
b.mkdir(exist_ok=True,parents=True)
math=os.getenv('MATHLIB_LEAN_PATH')
if not math:math=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
os.environ['LEAN_PATH']=os.pathsep.join([str(b), math])
print(subprocess.check_output(['lean','--version'],text=True).strip(),file=sys.stderr,flush=True)
def path(m):return Path(m.replace('.','/')+'.lean')
def obj(m):return b/path(m).with_suffix('.olean')
deps={}
def visit(m):
    if m in deps:return
    deps[m]=set(u for u in re.findall(r'(?m)^import ([\w.]+)',path(m).read_text()) if path(u).is_file())
    for u in sorted(deps[m]):visit(u)
visit(opts.target)
def build(m):
    out=obj(m);log=out.with_suffix('.txt')
    out.parent.mkdir(exist_ok=True,parents=True)
    if opts.work and out.exists() and log.exists() and all(out.stat().st_mtime>x.stat().st_mtime for x in [path(m),*(obj(u) for u in deps[m])]):return
    out.unlink(missing_ok=True)
    r=subprocess.run(['lean','-j2','-DwarningAsError=true','-o',str(out),str(path(m))],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log.write_text(r.stdout)
    if r.returncode:
        out.unlink(missing_ok=True)
        print(r.stdout[:4800],file=sys.stderr,flush=True)
        raise RuntimeError('Failed module '+m)
done=set();running={};remaining=set(deps)
with cf.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
    while remaining or running:
        ready=sorted(m for m in remaining if deps[m]<=done)
        for m in ready[:opts.jobs-len(running)]:
            remaining.remove(m);running[pool.submit(build,m)]=m
        if not running:raise RuntimeError('cyclic imports')
        finished,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
        for proc in finished:
            proc.result();m=running.pop(proc);done.add(m)
            if len(done)%10==0 or not remaining:print(f'{len(done)}/{len(deps)} {m}',file=sys.stderr,flush=True)
print(obj(opts.target).with_suffix('.txt').read_text(),end='')
