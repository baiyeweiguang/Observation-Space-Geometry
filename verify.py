"""Match the preprint statements and their page numbers to the recorded Lean declarations."""
from pathlib import Path
import hashlib,os,subprocess,sys,csv,re,collections
os.chdir(Path(__file__).resolve().parent)
if not __debug__:raise SystemExit('Run without -O')
def table(name):
 with open('docs/'+name+'.tsv',encoding='utf-8') as f:return list(csv.DictReader(f,delimiter='\t'))
def run(arg):subprocess.run([sys.executable,arg],check=True)
run('formal/index.py')
I={r['theorem']:r for r in table('theorems')}
A=table('coverage')
P=Path('paper')
aux=Path('evidence/numbering.aux').read_text()
nums={k:(v,p) for k,v,p in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{([^}]+)\}',aux)}
found=[]
for section in re.findall(r'\\input\{sections/(.*?)\}',(P/'main.tex').read_text()):
 t=(P/'sections'/(section+'.tex')).read_text()
 z=re.findall(r'\\begin\{(theorem|lemma|proposition|corollary)\}\[(.*?)\]\\label\{([^}]+)\}',t)
 assert len(z)==len(re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}',t))
 found.extend((section,*v) for v in z)
assert all(r["status"]=="E" for r in A)
assert len(A)==len(found)==len(set(x[3] for x in found))==73
for (sec,kind,name,tag),row in zip(found,A):
 assert [sec,kind,name,tag]==[row[x] for x in ('section','kind','title','label')]
 assert nums[tag]==(row['number'],row['page'])
 refs=[t for t in row['declarations'].split() if t!='-']
 assert bool(refs)==(row['status']!='N')
 assert row['modules'].split()==list(dict.fromkeys(I[t]['module_path'] for t in refs))
print('Matched paper labels, numbers, pages, and Lean names',collections.Counter(r['status'] for r in A))
locked={r['label']:r for r in table('locked')}
trace={r['label']:r for r in table('trace')}
assert len(locked)==len(trace)==73
assert sorted(int(r['id']) for r in locked.values())==list(range(1,74))
previous={r['label']:r for r in table('previous')}
added={'prop:progress','lem:gain','th:galerkin'}
assert len(previous)==70 and set(previous)==set(locked)-added
assert {t for r in A if r['label'] in added for t in r['declarations'].split()}=={t for t in I if t.startswith('OSGF.')}
assert sum(int(r['page'])<int(nums['refstart'][1]) for r in A)==44
assert len(re.findall(r'\\bibcite\{',aux))==53
assert len(I)==4121
for r in A:
 k=r['label']
 assert trace[k]['source']==r['section']
 pair=(trace[k]['previous'],trace[k]['previous_page'])
 if k in previous:
  assert pair==(previous[k]['number'],previous[k]['page'])
  for field in ('kind','status','declarations','modules','explanation'):
   assert previous[k][field]==r[field],(k,field)
 else:
  assert pair==('-','-') and k in added and int(locked[k]['id'])>70
 a=locked[k]
 assert all(trace[k][key]==val for key,val in a.items())
 assert all(trace[k][key]==r[key] for key in ('status','number','page'))
 assert trace[k]['primary']==r['declarations'].split()[0]
 body=(P/'sections'/(r['section']+'.tex')).read_text().split(r'\label{'+k+'}',1)[1].split(r'\end{'+r['kind']+'}',1)[0]
 assert hashlib.sha256(body.encode()).hexdigest()==a['sha256'],k
print('73 statements matched. Preserved all 70 earlier statements and their declaration lists.')
