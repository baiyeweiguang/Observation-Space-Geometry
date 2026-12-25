#pragma once
#include "border.hpp"
#include "range.hpp"
namespace testba {
// A second world-coordinate implementation. Eight points on identical pose
// support share pose broadcasts. Missing lanes have zero weight.
struct Cluster {
    int start,len,m,offset;
    int j[8];
    Lane use;
};
struct W8{
    vector<Cluster> b;
    vector<Rays> pix;
    W8(const Model& z){
        vector<int> last(size_t(z.n)*z.span,-1);
        int size=0;
        for(int i=0;i<int(z.t.size());i++){
            const Track& t=z.t[i];int n=t.b+1;
            if(int(t.m.size())!=n)throw std::runtime_error("expects consecutive support");
            auto& k=last[size_t(t.p)*z.span+t.b];
            if(k<0||b[k].m==8){
                k=int(b.size());b.emplace_back(Cluster{t.p,n,0,size,{},{}});
                size+=n;
            }
            auto& a=b[k];a.j[a.m]=i;a.use[a.m++]=1.;
        }
        pix.resize(size);
        for(auto& a:b)for(int i=0;i<a.len;i++){
            auto& p=pix[a.offset+i];
            for(int u=0;u<a.m;u++)insert(p,u,z.t[a.j[u]].m[i].meas);
        }
    }
    static inline Rays batch(const Cluster& a,const State& s){
        Rays P{};
        for(int k=0;k<8;k++)insert(P,k,s.P[a.j[k<a.m?k:0]]);
        return P;
    }
    static inline Rays project(const Camera& c,Rays P){
        P.x-=c.C.x;P.y-=c.C.y;P.z-=c.C.z;
        auto rot=[P](Vec u){return u.x*P.x+u.y*P.y+u.z*P.z;};
        return {rot(c.R[0]),rot(c.R[1]),rot(c.R[2])};
    }
    // J_position = -J_point. The translation rows of J^T J already
    // contain the point cross blocks and three point normal rows.
    template<bool stereo> static inline void rows(const Camera& c,double baseline,Rays P,Rays obs,Lane J[][7]){
        auto p=project(c,P);Lane h=1./p.z,x=p.x*h,y=p.y*h;
        constexpr int K=stereo?3:2;
        J[0][0]=-x*y;J[0][1]=1.+x*x;J[0][2]=-y;J[0][6]=x-obs.x;
        J[1][0]=-1.-y*y;J[1][1]=x*y;J[1][2]=x;J[1][6]=y-obs.y;
        if(stereo){
            Lane r=x-baseline*h;J[2][0]=-r*y;J[2][1]=1.+r*x;J[2][2]=-y;J[2][6]=r-obs.z;
        }
        #pragma GCC unroll 3
        for(int k=0;k<K;k++){
            Vec u=c.R[k==1],v=c.R[2];Lane t=(k==1?y:k==2?x-baseline*h:x);
            J[k][3]=h*(t*v.x-u.x);J[k][4]=h*(t*v.y-u.y);J[k][5]=h*(t*v.z-u.z);
        }
    }
    // Two transverse directions and a radial direction through the anchor.
    // Jp(P-Ci)=0 for monocular rows, so Jp(P-Ca)=Jp(Ci-Ca).
    static inline Rays basis(const Camera& a,const Camera& c,Lane* t){
        auto col=[&](Vec v){return t[3]*v.x+t[4]*v.y+t[5]*v.z;};
        return {col(a.R[0]),col(a.R[1]),col(c.C-a.C)};
    }
    template<bool stereo,bool gradientOnly=false,bool stable=false> bool build(const Model& z,const State& s,Border& H,double mu){
        if constexpr(gradientOnly)std::fill(H.g.begin(),H.g.end(),0.);
        else H.clear();
        vector<Rays> Q(z.span*6+1);
        for(const auto& a:b){
            Rays P=batch(a,s);
            Lane A{},B{},C{},D{},E{},F{};
            int dim=6*a.len,start=6*a.start;Q[dim]=Rays{};
            for(int j=0;j<a.len;j++){
                int f=a.start+j;
                Lane J[3][7];
                rows<stereo>(s.c[f],z.B,P,pix[a.offset+j],J);
                auto prod=[&](int i,int k)->Lane{
                    Lane v=J[0][i]*J[0][k]+J[1][i]*J[1][k];
                    if(stereo)v+=J[2][i]*J[2][k];
                    return v;
                };
                Lane T[6][6];
                #pragma GCC unroll 6
                for(int i=0;i<6;i++){
                    #pragma GCC unroll 6
                    for(int k=0;k<=i;k++)T[i][k]=T[k][i]=prod(i,k);
                }
                Rays p0{},p1{};
                if constexpr(stable){
                    static_assert(!stereo);
                    const auto& anchor=s.c[a.start+a.len/2];
                    p0=basis(anchor,s.c[f],J[0]);p1=basis(anchor,s.c[f],J[1]);
                    for(auto d:{p0,p1}){
                        A+=d.x*d.x;B+=d.x*d.y;C+=d.x*d.z;D+=d.y*d.y;E+=d.y*d.z;F+=d.z*d.z;
                    }
                    Q[dim]=Q[dim]-J[0][6]*p0-J[1][6]*p1;
                }else{
                    A+=T[3][3];B+=T[3][4];C+=T[3][5];D+=T[4][4];E+=T[4][5];F+=T[5][5];
                    Q[dim]=Q[dim]-Rays{prod(3,6),prod(4,6),prod(5,6)};
                }
                #pragma GCC unroll 6
                for(int i=0;i<6;i++){
                    int l=6*f+i;
                    bool free=f&&!(f==1&&!stereo&&i==3+z.axis);
                    if constexpr(stable)Q[6*j+i]=free?Lane{}*p0-J[0][i]*p0-J[1][i]*p1:Rays{};
                    else Q[6*j+i]=free?Rays{-T[3][i],-T[4][i],-T[5][i]}:Rays{};
                    if(free){
                        H.g[l]+=total(a.use*prod(i,6));
                        if constexpr(gradientOnly)continue;
                        auto p=H.row(l)-i;
                        for(int k=0;k<=i;k++)if(stereo||f!=1||k!=3+z.axis)p[k]+=total(a.use*T[i][k]);
                        H.d[l]+=total(a.use*T[i][i]);
                    }
                }
            }
            A+=mu*_mm512_max_pd(A,fill(1e-14));D+=mu*_mm512_max_pd(D,fill(1e-14));F+=mu*_mm512_max_pd(F,fill(1e-14));
            auto invsqrt=[](Lane x){return 1./_mm512_sqrt_pd(x);};
            Lane a0=invsqrt(A),b0=B*a0,c0=C*a0,d0=invsqrt(D-b0*b0),e0=(E-b0*c0)*d0;
            Lane f0=invsqrt(F-c0*c0-e0*e0);
            if(!positive(f0))return false;
            for(int j=0;j<=dim;j++){
                auto& v=Q[j];v.x*=a0;v.y=(v.y-b0*v.x)*d0;v.z=(v.z-c0*v.x-e0*v.y)*f0;
            }
            for(int i=0;i<dim;i++){
                auto v=a.use*Q[i];
                auto p=H.row(start+i)-i;
                H.g[start+i]-=total(inner(v,Q[dim]));
                if constexpr(!gradientOnly)for(int j=0;j<=i;j++)p[j]-=total(inner(v,Q[j]));
            }
        }
        return true;
    }
    template<bool stereo,bool stable=false> void points(const Model& z,const State& s,Border& H,vector<Vec>& step,double mu){
        for(const auto& a:b){
            Rays P=batch(a,s);Lane A{},B{},C{},D{},E{},F{};Rays G{};
            for(int j=0;j<a.len;j++){
                int f=a.start+j;Lane J[3][7];
                rows<stereo>(s.c[f],z.B,P,pix[a.offset+j],J);
                auto x=H.g.data()+6*f;
                #pragma GCC unroll 3
                for(int i=0;i<(stereo?3:2);i++){
                    Lane u=J[i][6];
                    #pragma GCC unroll 6
                    for(int k=0;k<6;k++)u+=J[i][k]*x[k];
                    Rays d{J[i][3],J[i][4],J[i][5]};
                    if constexpr(stable)d=basis(s.c[a.start+a.len/2],s.c[f],J[i]);
                    G=G+u*d;
                    A+=d.x*d.x;B+=d.x*d.y;C+=d.x*d.z;D+=d.y*d.y;E+=d.y*d.z;F+=d.z*d.z;
                }
            }
            A+=mu*_mm512_max_pd(A,fill(1e-14));D+=mu*_mm512_max_pd(D,fill(1e-14));F+=mu*_mm512_max_pd(F,fill(1e-14));
            Lane a0=1./A,b0=B*a0,c0=C*a0,d0=1./(D-b0*B),e0=(E-b0*C)*d0;
            Lane f0=1./(F-c0*C-e0*(E-b0*C));
            Lane y=G.y-b0*G.x,z0=(G.z-c0*G.x-e0*y)*f0;
            y=y*d0-e0*z0;
            Rays dp{a0*G.x-b0*y-c0*z0,y,z0};
            for(int k=0;k<a.m;k++){
                Vec dx=pick(dp,k);
                if constexpr(stable){
                    const auto& anchor=s.c[a.start+a.len/2];
                    dx=dx.x*anchor.R[0]+dx.y*anchor.R[1]+dx.z*(s.P[a.j[k]]-anchor.C);
                }
                step[a.j[k]]=dx;
            }
        }
    }
};
void reuseFactor(Border& H){
    for(int i=H.n-1;i>=0;i--){
        int k=i-H.first[i];auto p=H.row(i);
        Border::axpy(H.g.data()+H.first[i],p-k,k,H.g[i]);H.g[i]*=p[0];
    }
    for(int i=0;i<H.n;i++){
        double x=H.g[i];auto p=H.row(i);
        for(int j=H.first[i];j<i;j++)x+=p[j-i]*H.g[j];
        H.g[i]=-x;
    }
}
template<bool stable=false> Times world8(const Model& z,const State& init,Method rule,int refit,State* out=nullptr,int maxAge=0,bool centered=false){
    auto start=Clock::now();Times t;
    Border B(z,z.span,false,false);W8 w(z);State s=init,v=init;vector<Vec> p(z.t.size());
    double mu=0;t.init=t.final=loss(z,s,false);
    t.pack=millis(start);t.k=0;
    int age=maxAge;
    while(t.systems<40){
        t.systems++;double old=t.final;auto b=Clock::now();
        bool reuse=age<maxAge&&mu==0;
        bool ok;
        if(reuse){
            t.refresh++;++age;
            ok=z.mono()?w.build<false,true,stable>(z,s,B,mu):w.build<true,true>(z,s,B,mu);
        }else{
            age=mu>0?maxAge:0;
            ok=z.mono()?w.build<false,false,stable>(z,s,B,mu):w.build<true>(z,s,B,mu);
        }
        t.build+=millis(b);b=Clock::now();
        if(reuse&&ok)reuseFactor(B);else ok=ok&&B.factor(z,mu);
        t.linear+=millis(b);b=Clock::now();
        if(ok){
            if(z.mono())w.points<false,stable>(z,s,B,p,mu);else w.points<true>(z,s,B,p,mu);
            for(int k=0;k<9;k++){
                t.tests++;
                if(!update(z,s,B.g,p,rule,std::ldexp(1.,-k),v,centered))continue;
                if(refit)t.changed+=refit==2?releaseDepth(z,v):polish(z,v);
                double cost=loss(z,v,false);
                if(cost<old){
                    std::swap(s,v);t.final=cost;t.accepted++;
                    if(rule==Shift&&!s.local(z))throw std::runtime_error("invalid range");
#ifdef RECORD_PATH
                    recordStep(s);
#endif
                    break;
                }
            }
        }
        t.move+=millis(b);
        snapshot(t.systems,t.accepted,t.tests,t.refresh,t.final);
        if(reuse&&!(t.final<old)){age=maxAge;continue;}
        if(t.final<old){
            if(t.final<=replayGoal||old-t.final<=1e-7*old)break;
            mu=mu<1.e-13?0:mu*.15;
        }else{
            mu=mu==0?1.e-9:10*mu;
            if(mu>1e4)break;
        }
    }
    t.ms=millis(start);
    if(out)*out=std::move(s);
    return t;
}
}
