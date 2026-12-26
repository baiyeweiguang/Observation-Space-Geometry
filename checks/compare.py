from pathlib import Path as P
import csv, collections, os, re
exp={r['theorem']:set(r['axioms'].split(','))-{''} for r in csv.DictReader(open('docs/theorems.tsv'),delimiter='\t')}
if not __debug__:raise SystemExit('Run without -O')
assert len(exp)==4121
requested=P('checks/declarations.txt').read_text().splitlines()
combined=re.findall(r'\(reportedProof ([^\)]+)\)',P('checks/CombinedCheck.lean').read_text())
assert len(combined)==len(requested)==len(exp)
assert set(combined)==set(requested)==set(exp)
parents=collections.defaultdict(list)
out=collections.defaultdict(set)
queue=collections.deque()
for row in open(os.environ.get('OSG_DEP_GRAPH','checks/dependencies.tsv')):
 n,*xs=row.rstrip('\n').split('\t')
 if xs==['#axiom']: out[n].add(n);queue.append(n)
 else:
  for x in xs:parents[x].append(n)
while queue:
 a=queue.popleft()
 for p in parents[a]:
  if not out[a]<=out[p]:
   out[p]|=out[a]
   queue.append(p)
fail=[(n,ex,out[n]) for n,ex in exp.items() if out[n]!=ex]
if fail: print('Mismatches',len(fail),fail[:5])
assert not fail
print('4121/4121 match individual stored axiom memberships')
