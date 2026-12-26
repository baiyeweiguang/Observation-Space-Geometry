import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,bz2,sys,hashlib,json
from pathlib import Path
from scipy.spatial.transform import Rotation
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components,minimum_spanning_tree,breadth_first_order
def load(p):
 raw=p.read_bytes()
 h=hashlib.sha256(raw).hexdigest()
 assert h+'  '+p.name in Path(__file__).with_name('input.sha256').read_text()
 buf=bz2.decompress(raw)
 head,all=buf.split(b'\n',1);del buf
 n,k,m=map(int,head.split())
 x=np.fromstring(all,dtype=float,sep=' ');del all
 assert x.size==4*m+9*n+3*k
 o=x[:4*m].reshape(-1,4)
 C=x[4*m:4*m+9*n].reshape(n,9);P=x[-3*k:].reshape(-1,3)
 ids=np.argsort(o[:,1],kind='stable');o=o[ids]
 a,j=o[:,:2].T.astype('i');y=o[:,2:]
 l=np.bincount(j,minlength=k);ptr=np.r_[0,l.cumsum()]
 A=coo_matrix((np.ones(m,dtype=np.int32),(a,j)),shape=(n,k)).tocsr()
 assert A.nnz==m
 W=(A@A.T).tocsr()
 root=int(np.argmax(W.diagonal()))
 nc,labels=connected_components(W)
 W.setdiag(0);W.eliminate_zeros()
 distance=np.linalg.norm(C[:,3:6],axis=1)
 far=distance>100*np.median(distance)
 # Prevent near-affine cameras from becoming remote pivots of an entire subtree.
 V=W.tocoo()
 cost=-V.data.astype(float)/(1+1e8*(far[V.row].astype(float)+far[V.col].astype(float)))
 tree=minimum_spanning_tree(coo_matrix((cost,(V.row,V.col)),shape=(n,n)).tocsr())
 order,parent=breadth_first_order(tree,root,directed=False)
 assert len(order)==n
 # Original camera indices are retained. Store a parent-first DFS for the tree chart.
 parent[root]=-1
 depth=np.zeros(n,dtype='i')
 for i in order[1:]:depth[i]=1+depth[parent[i]]
 children=[[] for i in range(n)]
 for i in order[1:]:children[parent[i]].append(int(i))
 def dfs(i):
    yield i
    for child in children[i]:yield from dfs(child)
 sys.setrecursionlimit(10000)
 indices=np.array(list(dfs(root)),dtype='i')
 R=Rotation.from_rotvec(C[:,:3]).as_matrix()
 center=-np.einsum('nji,nj->ni',R,C[:,3:6])
 e=bad=0
 zs=np.empty(m)
 for i in range(0,m,100000):
    sl=slice(i,i+100000);t=a[sl]
    q=np.einsum('nij,nj->ni',R[t],P[j[sl]]-center[t])
    zs[sl]=-q[:,2];bad+=int(sum(q[:,2]>=0))
    u=q[:,:2]/(-q[:,2:])
    r=(u*u).sum(1)
    proj=u*(C[t,6]*(1+r*(C[t,7]+r*C[t,8])))[:,None]
    e+=np.square(proj-y[sl]).sum()
 g=np.maximum.reduceat(a,ptr[:-1])-np.minimum.reduceat(a,ptr[:-1])
 summary=dict(path=p.name,sha256=h,cams=n,pts=k,obs=m,edges=W.nnz//2,components=nc,root=root,farParents=int(sum(far[parent[order[1:]]])),treeDepth=int(depth.max()),meanDepth=depth.mean(),maxTrack=int(l.max()),minTrack=int(l.min()),pairs=int((l*l+l).sum()//2),nonconsec=float(np.mean(g+1!=l)),badDepth=bad,minDepth=zs.min(),sse0=e,rms0=np.sqrt(e/(2*m)),minf=C[:,6].min(),maxf=C[:,6].max())
 print(json.dumps(summary),flush=True);p.with_suffix('.json').write_text(json.dumps(summary,indent=2))
 assert l.min()>=2
 with p.with_suffix('.bin').open('wb') as f:
    for arr in [np.array([n,k,m],'<i4'),C,P,ptr.astype('<i4'),a.astype('<i4'),y,indices,parent.astype('<i4')]:arr.tofile(f)
if __name__=='__main__':
 for p in sys.argv[1:]:load(Path(p))
