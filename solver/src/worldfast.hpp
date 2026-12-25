#pragma once
#include "guard.hpp"
namespace testba {
// Optional replay to a common externally supplied objective threshold.
inline double replayGoal=0;
// Store the ordinary world Schur matrix by envelope. Bounds are recomputed for each dataset.
struct Profile{
    int n;
    vector<int> first,ending;
    V h,g,d,back;
    explicit Profile(const Model& z):n(z.n*6),first(n),ending(n),g(n),d(n),back(sizeOfBlocks(z,false)){
        for(int i=0;i<n;i++)first[i]=i-i%6;
        for(const auto& t:z.t){
            for(const auto& m:t.m)for(int i=6*m.frame;i<6*m.frame+6;i++)
                first[i]=std::min(first[i],6*t.p);
        }
        size_t entries=0;
        for(int i=0;i<n;i++){
            entries+=i-first[i]+1;
            if(entries>=size_t(1)<<30)throw std::runtime_error("skyline too large");
            ending[i]=int(entries-1);
        }
        h.resize(entries);
    }
    double* row(int i){return h.data()+ending[i];}
    bool factor(const Model& z,double mu){
        for(int i=0;i<n;i++){
            double* a=row(i);
            bool fixed=i<6||(z.mono()&&i==9+z.axis);
            a[0]+=fixed?1:mu*max(1.e-14,d[i]);
            for(int j=first[i];j<=i;j++){
                int left=max(first[i],first[j]);
                const double* x=a+(left-i),*y=row(j)+(left-j);
                double v=a[j-i];
                for(int k=0;k<j-left;k++)v-=x[k]*y[k];
                if(i>j)a[j-i]=v*row(j)[0];
                else{
                    if(!(v>0.))return false;
                    a[0]=1/std::sqrt(v);
                }
            }
            double v=-g[i];
            for(int j=first[i];j<i;j++)v-=a[j-i]*g[j];
            g[i]=v*a[0];
        }
        for(int i=n-1;i>=0;i--){
            double* a=row(i);double v=g[i]*a[0];g[i]=v;
            for(int j=first[i];j<i;j++)g[j]-=v*a[j-i];
        }
        return true;
    }
};
template<bool stereo,class Storage>
void pixelBlock(const Model& z,const Camera& c,Vec P,const Mark& m,int offset,Storage& H,PointBlock& M){
    int start=m.frame*6;
    Vec a=applyR(c.R,P-c.C);double inv=1/a.z,u=a.x*inv,v=a.y*inv,b=u-z.B*inv;
    double r[3]={u-m.meas.x,v-m.meas.y,b-m.meas.z};
    constexpr int n=stereo?3:2;
    double J[3][6]={{-u*v,1+u*u,-v},{-1-v*v,u*v,u},{-b*v,1+b*u,-v}};
    double Jp[3][3];
    put(Jp[0],inv*(c.R[0]-u*c.R[2]));
    put(Jp[1],inv*(c.R[1]-v*c.R[2]));
    if(stereo)put(Jp[2],inv*(c.R[0]-b*c.R[2]));
    for(int i=0;i<n;i++){
        for(int k=0;k<3;k++)J[i][3+k]=-Jp[i][k];
        if(start==0)std::fill_n(J[i],6,0.);
        if(!stereo&&start==6)J[i][3+z.axis]=0.;
    }
    for(int k=0;k<3;k++){
        auto* e=M.row(k);
        for(int i=0;i<n;i++){
            double x=Jp[i][k];
            e[M.n]+=x*r[i];
            for(int j=0;j<=k;j++)M.H[3*k+j]+=x*Jp[i][j];
        }
        for(int j=0;j<6;j++){
            double x=0.;
            for(int i=0;i<n;i++)x+=Jp[i][k]*J[i][j];
            e[start-offset+j]=x;
        }
    }
    for(int k=0;k<6;k++){
        int g=start+k;double* e=H.row(g)-k;
        for(int i=0;i<n;i++){
            double x=J[i][k];
            H.g[g]+=x*r[i];H.d[g]+=x*x;
        }
        for(int j=0;j<=k;j++){
            double x=0.;
            for(int i=0;i<n;i++)x+=J[i][k]*J[i][j];
            e[j]+=x;
        }
    }
}
template<int size,class Storage> bool eliminate(PointBlock& M, Storage& P,int start,double mu){
    int n=size?size:M.n;
    auto& Q=M;
    for(int i=0;i<3;i++)Q.H[4*i]+=mu*max(Q.H[4*i],1e-14);
    for(int i=0;i<3;i++){
        double d=Q.H[4*i];
        for(int j=0;j<i;j++)d-=Q.H[3*i+j]*Q.H[3*i+j];
        if(!(d>0))return false;
        Q.H[4*i]=std::sqrt(d);
        double c=1/Q.H[4*i];
        for(int j=i+1;j<3;j++){
            double a=Q.H[3*j+i];
            for(int l=0;l<i;l++)a-=Q.H[3*j+l]*Q.H[3*i+l];
            Q.H[3*j+i]=a*c;
        }
        double* u=Q.row(i);
        for(int l=0;l<i;l++){
            const double* v=Q.row(l);double x=Q.H[3*i+l];
            for(int j=0;j<=n;j++)u[j]-=x*v[j];
        }
        for(int j=0;j<=n;j++)u[j]*=c;
    }
    const double *a=M.row(0),*b=M.row(1),*c=M.row(2);
    for(int i=0;i<n;i++){
        P.g[start+i]-=a[i]*a[n]+b[i]*b[n]+c[i]*c[n];
        double *t=P.row(start+i)-i;
        for(int j=0;j<=i;j++)t[j]-=a[i]*a[j]+b[i]*b[j]+c[i]*c[j];
    }
    return true;
}
template<bool stereo> bool buildWorld(const Model& z,const State& s,Profile& P,double mu){
    for(auto* v:{&P.h,&P.g,&P.d,&P.back})std::fill(v->begin(),v->end(),0.);
    double* mem=P.back.data();
    for(size_t j=0;j<z.t.size();j++){
        const auto& t=z.t[j];
        // The fast kernel expects tracks that are consecutive in stored pose order.
        if(t.b+1!=int(t.m.size()))throw std::runtime_error("nonconsecutive world fast input");
        int n=6*(t.b+1),o=6*t.p;
        PointBlock M(mem,n);
        mem+=9+3*(n+1);
        for(const auto& m:t.m)pixelBlock<stereo>(z,s.c[m.frame],s.P[j],m,o,P,M);
        if(!(n==18?eliminate<18>(M,P,o,mu):eliminate<0>(M,P,o,mu)))return false;
    }
    return true;
}
Trace skyline(const Model& z,const State& init,Method m,double stop=1e-7){
    auto start=Clock::now();Profile sys(z);Trace t;
    State s=init,v=init;
    vector<Vec> p(z.t.size());
    double mu=0;t.init=t.final=loss(z,s,false);
    while(t.systems<40){
        t.systems++;
        auto b=Clock::now();
        bool ok=z.mono()?buildWorld<false>(z,s,sys,mu):buildWorld<true>(z,s,sys,mu);
        t.build+=millis(b);b=Clock::now();
        ok=ok&&sys.factor(z,mu);
        t.linear+=millis(b);
        double old=t.final;
        if(ok){
            auto* ptr=sys.back.data();
            for(size_t j=0;j<z.t.size();j++){
                const auto& tr=z.t[j];int n=6*(tr.b+1);
                PointBlock a(ptr,n);
                p[j]=a.back(sys.g.data()+6*tr.p);
                ptr+=9+3*(n+1);
            }
            for(int k=0;k<9;k++){
                t.tests++;
                double a=std::ldexp(1.,-k);
                double cost=update(z,s,sys.g,p,m,a,v)?loss(z,v,false):inf;
                if(cost<old){
                    std::swap(s,v);t.final=cost;t.accepted++;
                    if((m==Transport||m==Shift)&&!s.local(z))throw std::runtime_error("chart lost");
                    break;
                }
            }
        }
        if(t.final<old){
            if(t.final<=replayGoal||old-t.final<=stop*old)break;
            mu=mu<1.e-13?0:mu*.15;
        }else{
            mu=mu==0?1.e-9:10*mu;
            if(mu>1e4)break;
        }
    }
    t.ms=millis(start);
#ifdef OSG_RECORD
    recordState(s);
#endif
    return t;
}
}
