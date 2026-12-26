#pragma once
#include <Eigen/Core>
#include <Eigen/Cholesky>
#include <Eigen/SparseCholesky>
#include "model.hpp"

namespace stereo {
using E3 = Eigen::Vector3d;
using E6 = Eigen::Matrix<double,6,1>;
using M33 = Eigen::Matrix3d;
using M36 = Eigen::Matrix<double,3,6>;
using M66 = Eigen::Matrix<double,6,6>;
inline E3 col(Vec x){return {x.x,x.y,x.z};}
inline Vec vec(const E3& x){return {x[0],x[1],x[2]};}

// Normalized stereo coordinates. Rotation acts on the left and C is a
// world-frame center, hence the last three columns are exactly -J_point.
struct StereoRow {
    M36 J;
    E3 residual;
    StereoRow(const Camera& c,Vec P,double b,Vec obs){
        Vec q=applyR(c.R,P-c.C);
        double iz=1./q.z,x=q.x*iz,y=q.y*iz,r=(q.x-b)*iz;
        residual=E3(x,y,r)-col(obs);
        J.leftCols<3>() << -x*y, 1+x*x, -y,
                            -1-y*y, x*y, x,
                            -r*y, 1+r*x, -y;
        J.block<1,3>(0,3)=col(iz*(x*c.R[2]-c.R[0])).transpose();
        J.block<1,3>(1,3)=col(iz*(y*c.R[2]-c.R[1])).transpose();
        J.block<1,3>(2,3)=col(iz*(r*c.R[2]-c.R[0])).transpose();
    }
};

// A fixed graph determines the block envelope. Each track is consecutive,
// so every lower block within a column's envelope belongs to a track.
// The first camera is omitted from the sparse system.
struct EigenSchur {
    // The original block layout and camera-diagonal scratch are allocated
    // inside the measured interval. The operator acts on the block envelope.
    Eigen::SparseMatrix<double> S;
    struct Slice {
        size_t a,b;
        int lo,hi;
    };
    vector<Slice> slices;
    vector<int> offset;
    vector<M66> blocks;
    vector<E6> grad,diag;
    vector<M33> inverseD;
    vector<E3> rhsP;
    V g;
    const State* origin=nullptr;
    // Point metric in camera coordinates. For v=R dx, return J_pi^T J_pi v.
    static inline Vec metric(Vec q, double B, Vec v){
        const double r=1./q.z, u=q.x*r, w=q.y*r, h=(q.x-B)*r;
        const double a=v.x-u*v.z,b=v.y-w*v.z,c=v.x-h*v.z;
        return (r*r)*Vec{a+c,b,-(u*a+w*b+h*c)};
    }
    explicit EigenSchur(const Model& z):S(6*(z.n-1),6*(z.n-1)),offset(z.n+1),
        grad(z.n),diag(z.n),inverseD(z.t.size()),rhsP(z.t.size()),g(6*z.n){
        vector<int> end(z.n);
        std::iota(end.begin(),end.end(),0);
        long long weight=0;
        for(const auto& t:z.t){end[t.p]=max(end[t.p],t.p+t.b);weight+=(t.b+1LL)*(t.b+8);}
        for(int i=1;i<z.n;i++)end[i]=max(end[i],end[i-1]);
        for(int i=0;i<z.n;i++){
            if(offset[i]+end[i]-i+1>7000000)throw std::runtime_error("Schur envelope too large");
            offset[i+1]=offset[i]+end[i]-i+1;
        }
        blocks.resize(offset.back());
        // Fixed work partitions make the reduction independent of thread count.
        size_t start=0;int lo=z.n,hi=-1;
        long long load=0;
        for(size_t j=0;j<z.t.size();++j){
            const auto& t=z.t[j];lo=std::min(lo,t.p);hi=std::max(hi,t.p+t.b);
            load+=(t.b+1LL)*(t.b+8);
            if(load>=weight/32||j+1==z.t.size()){
                slices.push_back({start,j+1,lo,hi});
                start=j+1;
                lo=z.n;hi=-1;load=0;
            }
        }
    }
    M66& block(int i,int k){return blocks[offset[k]+i-k];}

    #include "quick.inc"
    #include "packed.inc"
    double pointGain=0;
    bool edgeBuild(const Model& z,const State& s){
        origin=&s;
        struct Sum {vector<E6> g;vector<M66> b;double gain=0;bool ok=true;};
        vector<Sum> sums(slices.size());
        #pragma omp parallel for schedule(dynamic,1) if(z.marks>=30000)
        for(int w=0;w<int(slices.size());w++){
            auto& a=sums[w];auto q=slices[w];
            a.g.assign(q.hi-q.lo+1,E6::Zero());
            a.b.assign(offset[q.hi+1]-offset[q.lo],M66::Zero());
            auto B=[&](int i,int k)->M66&{return a.b[offset[k]-offset[q.lo]+i-k];};
#if defined(__AVX512F__) && defined(__GNUC__) && !defined(OSG_UNPACKED)
            a.ok=packedEdge(z,s,q,a);
            continue;
#else
            vector<M36> scratch(z.span);
            auto h=scratch.data();
            for(size_t j=q.a;j<q.b;++j){
                const auto& t=z.t[j];M33 D=M33::Zero();E3 u=E3::Zero();
                for(const auto& o:t.m){
                    int f=o.frame;
                    StereoRow row(s.c[f],s.P[j],z.B,o.meas);
                    E6 v=row.J.transpose()*row.residual;
                    a.g[f-q.lo]+=v;u-=v.tail<3>();
                    auto& hh=h[f-t.p];
                    hh.noalias()=-row.J.rightCols<3>().transpose()*row.J;
                    D-=hh.rightCols<3>();
                }
                if(!pointInverse(D,inverseD[j])){a.ok=false;break;}
                rhsP[j].noalias()=inverseD[j]*u;
                a.gain+=u.dot(rhsP[j]);
                for(int k=0;k<=t.b;k++){
                    a.g[t.p+k-q.lo].noalias()-=h[k].transpose()*rhsP[j];
                    if(k==t.b)break;
                    M36 v=inverseD[j]*h[k];
                    for(int i=k+1;i<=t.b;i++)subOuter(B(t.p+i,t.p+k),h[i],v);
                }
            }
#endif
        }
        pointGain=0;
        for(auto& a:sums){if(!a.ok)return false;pointGain+=a.gain;}
        #pragma omp parallel for if(z.n>400 && z.marks>=30000)
        for(int k=0;k<z.n;k++){
            grad[k].setZero();diag[k].setZero();
            for(int i=offset[k];i<offset[k+1];i++)blocks[i].setZero();
            for(size_t w=0;w<slices.size();w++){
                auto q=slices[w];if(k<q.lo||k>q.hi)continue;
                auto& a=sums[w];grad[k]+=a.g[k-q.lo];
                for(int i=offset[k];i<offset[k+1];i++)blocks[i]+=a.b[i-offset[q.lo]];
            }
        }
        return true;
    }
    #include "edge.inc"
    void points(const Model& z,vector<Vec>& p)const{
        const auto& s=*origin;
        vector<Vec> vel(z.n);
        for(int f=0;f<z.n;++f)vel[f]=applyR(s.c[f].R,at(g.data()+6*f+3));
        #pragma omp parallel for schedule(dynamic,1) if(z.marks>=30000)
        for(auto q:slices)for(size_t j=q.a;j<q.b;++j){
            Vec a{};
            for(const auto& ob:z.t[j].m){
                int f=ob.frame;const auto& c=s.c[f];
                Vec x=applyR(c.R,s.P[j]-c.C);
                a=a+applyT(c.R,metric(x,z.B,cross(at(g.data()+6*f),x)-vel[f]));
            }
            p[j]=vec(-rhsP[j]-inverseD[j]*col(a));
        }
    }
};
struct Six {Vec r{},c{};};
// Transpose of the edge decoder at the trial, followed by the
// transpose of the base encoder. The base pose is fixed.
void pullEdges(const State& s,const State& v,const V& step,vector<Six>& fresh,vector<Six>& base){
    for(int i=int(s.e.size())-1;i>=0;--i){
        const Edge &t=v.e[i],&b=s.e[i];
        Vec ga=fresh[i+1].r,gb=applyR(v.c[i].R,fresh[i+1].c);
        fresh[i].r=fresh[i].r+applyT(t.A,ga)+cross(gb,t.d);
        fresh[i].c=fresh[i].c+fresh[i+1].c;
        Vec u=.5*(at(step.data()+6*i+6)-applyR(b.A,at(step.data()+6*i)));
        Vec a=(1./(1.+dot(u,u)))*(ga-cross(u,ga));
        Vec w=applyT(s.c[i].R,gb);
        base[i+1].r=base[i+1].r+a;
        base[i+1].c=base[i+1].c+w;
        base[i].r=base[i].r-applyT(b.A,a)+cross(b.d,gb);
        base[i].c=base[i].c-w;
    }
}

// Both columns are differentiated at the accepted reconstruction v. The
// reference in f(s) - measured stays fixed through the entire path. Signs
// follow the original Schur builder, which stores positive gradients.
struct Corrector {
    struct Columns {Six a,b;};
    struct Partial {
        vector<Columns> cur,base;
        double aa=0,ab=0,bb=0;
    };
    static inline Vec pullPoint(const State& s,const State& v,int k,size_t j,
                                Vec gp,Six& cur,Six& old){
        Vec u=s.u[j],y=v.u[j],m=applyR(v.c[k].R,gp);
        double r=u.z/y.z;
        double dz=y.z>1e-6?r*(m.z+y.x*m.x+y.y*m.y):0.;
        Vec a=r*Vec{m.x,m.y,dz-u.x*m.x-u.y*m.y};
        cur.c=cur.c+gp;
        cur.r=cur.r+(1./y.z)*cross(m,{y.x,y.y,1.});
        gp=applyT(s.c[k].R,a);
        old.c=old.c-gp;
        old.r=old.r+(1./u.z)*cross({u.x,u.y,1.},a);
        return gp;
    }
    void run(const Model& z,const State& s,const State& v,EigenSchur& H){
        vector<Partial> sums(H.slices.size());
        H.flowPoint.resize(s.P.size());
        #pragma omp parallel for schedule(dynamic,1) if(z.marks>=30000)
        for(int w=0;w<int(H.slices.size());w++){
            auto q=H.slices[w];auto& acc=sums[w];
            acc.cur.resize(q.hi-q.lo+1);acc.base.resize(q.hi-q.lo+1);
            vector<Vec> anchor(z.span);
            for(size_t j=q.a;j<q.b;++j){
                const auto& t=z.t[j]; Vec ga{},gb{};
                for(const auto& ob:t.m){
                    int f=ob.frame;
                    const auto& cam=v.c[f];Vec xyz=applyR(cam.R,v.P[j]-cam.C);
                    const auto& ref=s.c[f];Vec r=applyR(ref.R,s.P[j]-ref.C);
                    anchor[f-t.p]=r;
                    double iz=1/xyz.z,x=xyz.x*iz,y=xyz.y*iz,u=(xyz.x-z.B)*iz,ir=1/r.z;
                    auto adj=[&](double dx,double dy,double du,Six& dst,Vec& gp){
                        Vec e=iz*Vec{dx+du,dy,-(x*dx+y*dy+u*du)};
                        Vec q=applyT(cam.R,e);
                        dst.r=dst.r+cross(xyz,e);dst.c=dst.c-q;gp=gp+q;
                    };
                    auto& dst=acc.cur[f-q.lo];
                    adj(x-ob.meas.x,y-ob.meas.y,u-ob.meas.z,dst.a,ga);
                    adj(r.x*ir-ob.meas.x,r.y*ir-ob.meas.y,(r.x-z.B)*ir-ob.meas.z,dst.b,gb);
                }
                int k=t.k;auto& cur=acc.cur[k-q.lo];auto& old=acc.base[k-q.lo];
                ga=pullPoint(s,v,k,j,ga,cur.a,old.a);
                gb=pullPoint(s,v,k,j,gb,cur.b,old.b);
                E3 pa=H.inverseD[j]*col(ga), pb=H.inverseD[j]*col(gb);
                acc.aa+=pa.dot(col(ga));acc.ab+=pa.dot(col(gb));acc.bb+=pb.dot(col(gb));
                H.rhsP[j]+=pa;H.flowPoint[j]=pb;
                for(const auto& ob:t.m){
                    const auto& c=s.c[ob.frame];Vec x=anchor[ob.frame-t.p];
                    auto reduce=[&](Vec p,Six& a){
                        Vec y=EigenSchur::metric(x,z.B,applyR(c.R,p));
                        a.r=a.r-cross(x,y);a.c=a.c+applyT(c.R,y);
                    };
                    auto& out=acc.base[ob.frame-q.lo];
                    reduce(vec(pa),out.a);reduce(vec(pb),out.b);
                }
            }
        }
        vector<Six> a(z.n),b(z.n),a0(z.n),b0(z.n);
        H.paa=H.pab=H.pbb=0;
        for(size_t w=0;w<sums.size();w++){
            auto q=H.slices[w];auto& r=sums[w];
            H.paa+=r.aa;H.pab+=r.ab;H.pbb+=r.bb;
            for(int i=q.lo;i<=q.hi;i++){
                auto add=[](Six& u,Six v){u.r=u.r+v.r;u.c=u.c+v.c;};
                add(a[i],r.cur[i-q.lo].a);add(a0[i],r.base[i-q.lo].a);
                add(b[i],r.cur[i-q.lo].b);add(b0[i],r.base[i-q.lo].b);
            }
        }
        pullEdges(s,v,H.g,a,a0);pullEdges(s,v,H.g,b,b0);
        H.flowGrad.resize(z.n);
        for(int i=1;i<z.n;i++){
            H.grad[i]<<col(a0[i].r),col(a0[i].c);
            H.flowGrad[i]<<col(b0[i].r),col(b0[i].c);
        }
        V old=H.g;
        if(!H.iterative(z,s,nullptr,true))throw std::runtime_error("camera correction failed");
        for(size_t i=6;i<H.g.size();++i)H.g[i]+=old[i];
    }
};
} // namespace stereo
