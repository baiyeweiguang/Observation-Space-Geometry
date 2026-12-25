"""Estimate the starting camera chain from the measured images only."""
import frontend as fe
from frontend import np,cv2,Path,get_context,N,time,sys,os
from scipy.spatial import cKDTree
def run(i):
    path=fe.root/'edges'/('%06d.npy'%i)
    if path.exists():return len(np.load(path))-3
    def features(j):
        return np.load(fe.root/'features'/('%06d.npy'%j))[:,:3].copy()
    p=features(i);q=features(i+1)
    a=fe.image(i,0);b=fe.image(i+1,0)
    v,ok,err=cv2.calcOpticalFlowPyrLK(a,b,p[:,:2].copy(),None,winSize=(17,17),maxLevel=3,
                 criteria=(cv2.TERM_CRITERIA_COUNT|cv2.TERM_CRITERIA_EPS,15,.015))
    src=np.flatnonzero((ok.ravel()>0)&(err.ravel()<19))
    dist,to=cKDTree(q[:,:2]).query(v[src],distance_upper_bound=1.5)
    o=np.flatnonzero(dist<1.5)
    o=o[np.argsort(dist[o],kind='stable')]
    _,u=np.unique(to[o],return_index=True)
    idx=src[o[u]];jdx=to[o[u]]
    f,B,center=fe.f,fe.B,fe.center
    Z=f*B/(p[idx,0]-p[idx,2])
    X=np.c_[(p[idx,:2]-center)/f,np.ones(len(idx))]*Z[:,None]
    K=np.array([[f,0,center[0]],[0,f,center[1]],[0,0,1.]])
    cv2.setRNGSeed(99+i)
    ok,rv,t,inl=cv2.solvePnPRansac(X,v[idx].copy(),K,None,iterationsCount=150,
                 reprojectionError=2.5,confidence=.999,flags=cv2.SOLVEPNP_EPNP)
    assert ok and len(inl)>10,(i,len(idx))
    sel=inl.ravel()
    rv,t=cv2.solvePnPRefineLM(X[sel],v[idx[sel]].copy(),K,None,rv,t)
    R=cv2.Rodrigues(rv)[0]
    Y=X@R.T+t.T
    pred=f*Y[:,:2]/Y[:,2:]+center
    error=np.linalg.norm(pred-q[jdx,:2],axis=1)
    keep=(Y[:,2]>1.)&(error<3.)&(abs(pred[:,0]-f*B/Y[:,2]-q[jdx,2])<3.)
    matches=np.c_[idx[keep],jdx[keep],error[keep],dist[o[u]][keep]]
    assert len(matches)>=6,(i,len(idx),len(matches))
    rec=np.vstack([np.c_[R,t],matches])
    with path.with_suffix('.tmp').open('wb') as h:np.save(h,rec)
    os.replace(path.with_suffix('.tmp'),path)
    return len(matches)
if __name__=='__main__':
    folder=Path(sys.argv[1]);(folder/'edges').mkdir(exist_ok=True)
    njobs=int(sys.argv[2]) if len(sys.argv)>2 else 6
    when=time.monotonic()
    with get_context('fork').Pool(njobs,initializer=fe.start,initargs=(folder,)) as pool:
        total=0;minimum=1.e6
        for n,count in enumerate(pool.imap_unordered(run,range(N-1),chunksize=5),1):
            total+=count;minimum=min(minimum,count)
            if n%250==0 or n==N-1:print(n,total,'links, min',minimum,round(time.monotonic()-when,2),flush=True)
