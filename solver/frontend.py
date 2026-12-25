"""Extract consecutive, rectified stereo tracks from KITTI odometry sequences.
No pose ground truth is loaded. Pixel coordinates come from detected left corners
and subpixel right-image optical flow.
"""
import zipfile, time, os, sys
from pathlib import Path
from multiprocessing import get_context
import numpy as np
import cv2
cv2.setNumThreads(1)
cv2.ocl.setUseOpenCL(False)
def sequence(folder):
    marker=folder/'seq'
    code=marker.read_text().strip() if marker.exists() else '02'
    if len(code)!=2 or not code.isdigit(): raise ValueError("invalid KITTI sequence")
    return code

def frame_count(folder):
    with zipfile.ZipFile(folder/'calib.zip') as archive:
        return len(archive.read(f'dataset/sequences/{sequence(folder)}/times.txt').splitlines())

def calibration(folder):
    data=zipfile.ZipFile(folder/'calib.zip').read(f'dataset/sequences/{sequence(folder)}/calib.txt').decode().splitlines()
    K=np.array([[float(x) for x in row.split()[1:]] for row in data[:2]]).reshape(2,3,4)
    f=K[0,0,0];center=K[0,:2,2];B=-K[1,0,3]/f
    return f,center,B
def start(folder):
    global root,seq,frames,f,center,B,matcher
    root=folder
    seq=sequence(folder)
    f,center,B=calibration(folder)
    z=folder/'gray_stub'
    if not z.exists():z=folder/'gray.zip'
    frames=zipfile.ZipFile(z)
    matcher=cv2.StereoSGBM_create(0,48,5,8*25,32*25,1,31,10,40,2,cv2.STEREO_SGBM_MODE_SGBM)
def image(i,c):
    name=f'dataset/sequences/{seq}/image_%d/%06d.png'%(c,i)
    a=cv2.imdecode(np.frombuffer(frames.read(name),np.uint8),cv2.IMREAD_GRAYSCALE)
    assert a is not None and a.ndim==2
    return a
def flow(a,b,p,q,level):
    return cv2.calcOpticalFlowPyrLK(a,b,np.ascontiguousarray(p,np.float32),np.array(q,np.float32,copy=True,order='C'),
        winSize=(15,15),maxLevel=level,criteria=(cv2.TERM_CRITERIA_COUNT|cv2.TERM_CRITERIA_EPS,12,.015),
        flags=cv2.OPTFLOW_USE_INITIAL_FLOW,minEigThreshold=1.e-4)
def frame(i):
    path=root/'features'/('%06d.npy'%i)
    if path.exists():return len(np.load(path,mmap_mode='r'))
    a=image(i,0);b=image(i,1)
    h,w=a.shape
    size=(w//2,h//2)
    s=matcher.compute(cv2.resize(a,size,interpolation=cv2.INTER_AREA),
                      cv2.resize(b,size,interpolation=cv2.INTER_AREA)).astype(np.float32)/8.
    u=cv2.goodFeaturesToTrack(a,5400,.0015,5,blockSize=5).reshape(-1,2)
    k=u.astype(np.int32)//2
    d=s[np.minimum(k[:,1],size[1]-1),np.minimum(k[:,0],size[0]-1)]
    keep=(d>=5)&(d<92)&(u[:,0]-d>8)&(u[:,0]<w-9)&(u[:,1]>8)&(u[:,1]<h-9)
    u=u[keep];v=u.copy();v[:,0]-=d[keep]
    v,ok,err=flow(a,b,u,v,0)
    check,ok2,_=flow(b,a,v,u,0)
    disp=u[:,0]-v[:,0]
    good=(ok[:,0]>0)&(ok2[:,0]>0)&(err[:,0]<18)&(abs(v[:,1]-u[:,1])<.8)&(disp>5)&(disp<94)&(np.sum((check-u)**2,axis=1)<.65**2)
    u=u[good];v=v[good];disp=disp[good]
    y=np.c_[u,v[:,0]].astype(np.float32)
    arr=y
    assert len(arr)>0 and np.isfinite(arr).all()
    with path.with_suffix('.tmp').open('wb') as h:np.save(h,arr)
    os.replace(path.with_suffix('.tmp'),path)
    return len(y)
if __name__=='__main__':
    folder=Path(sys.argv[1]);(folder/'features').mkdir(exist_ok=True)
    batch=int(sys.argv[2]) if len(sys.argv)>2 else frame_count(folder)
    jobs=int(sys.argv[3]) if len(sys.argv)>3 else 6
    when=time.monotonic()
    with get_context('fork').Pool(jobs,initializer=start,initargs=(folder,)) as pool:
        total=0
        for n,count in enumerate(pool.imap_unordered(frame,range(batch),chunksize=8),1):
            total+=count
            if n%250==0 or n==batch:print(n,total/1.e6,'million stereo matches',round(time.monotonic()-when,2),flush=True)
