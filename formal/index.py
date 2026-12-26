"""Cross-index declarations, axiom queries, compiled evidence and source locations."""
import os, re, sys, pathlib, csv
from pathlib import Path
os.chdir(Path(__file__).parent)
assert __debug__, "use normal Python, without -O"
queries={}
roots={r['module']:r['volume'] for r in csv.DictReader(open('../docs/volumes.tsv'),delimiter='\t')}
roots['Integrated']='Integrated'
for mod in ('TrackBounds','Gate','Stress','Windows','RankSix'):
    roots[mod]='Stereo'
roots['OSGPath']='Path'
roots['OSGFull']='Dynamics'
roots['OSGF']='OSGF'
for audit,log,n in [('History','prior',1404),('Audit','core',132),
                    ('StereoAudit','stereo',47),('PathAudit','path',145),('FullAudit','full',2382),
                    ('OSGFAudit','osgf',11)]:
    names=re.findall(r'(?m)^#print axioms (\S+)',Path(audit+'.lean').read_text())
    assert len(names)==n
    text=Path('../evidence/'+log+'-axioms.txt').read_text().splitlines()
    assert len(text)==len(names)
    for k,line in zip(names,text):
        assert k not in queries
        m=re.fullmatch(r"'(\S+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line)
        assert m and m[1]==k,(k,line)
        deps=set(m[2].split(', ')) if m[2] else set()
        assert deps <= {'propext','Classical.choice','Quot.sound'},(k,deps)
        queries[k]=','.join(sorted(deps))
rows=[]
for p in sorted(Path('.').rglob('*.lean')):
    if any(s.startswith('.') for s in p.parts):continue
    vol=roots.get(p.parts[0].split('.')[0])
    ns=[]
    for i,line in enumerate(p.read_text().splitlines(),1):
        assert not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',line), (p,i)
        a=re.match(r'^namespace (\S+)',line)
        if a:ns.append(a[1])
        if line.startswith('end ') and ns:ns.pop()
        m=re.match(r'^(?:@\[.*?\] )?(?:theorem|lemma) ([^\s(:]+)',line)
        if not m:continue
        k='.'.join(ns+[m[1]])
        if k not in queries:
            candidates=[u for u in queries if u.endswith('.'+m[1]) and u.startswith(('OSGProof' if vol=='Integrated' else p.parts[0].split('.')[0])+'.')]
            assert len(candidates)==1,(p,i,k,candidates)
            k=candidates[0]
        assert vol and k in queries,(p,i,k)
        rows.append((vol,k,p.as_posix(),str(i),queries[k]))
assert len(rows)==len(queries)==len({r[1] for r in rows})==4121
data="volume\ttheorem\tmodule_path\tline\taxioms\n"+''.join('\t'.join(r)+'\n' for r in rows)
dest=Path('../docs/theorems.tsv')
if '--write' in sys.argv:dest.write_text(data)
else:assert data==dest.read_text()
print(f'{len(rows)} checked names, distinct and indexed. Only standard axioms in the saved reports.')
