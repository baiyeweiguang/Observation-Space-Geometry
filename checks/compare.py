from pathlib import Path as P
import csv, collections, os
exp={r['theorem']:set(r['axioms'].split(','))-{''} for r in csv.DictReader(open('docs/theorems.tsv'),delimiter='\t')}
assert len(exp)==4110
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
print('4110/4110 match individual stored axiom memberships')
