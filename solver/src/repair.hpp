#pragma once
#include "worldfast.hpp"
namespace testba {
// When a proposed inverse depth hits the lower bound, re-fit only its two
// anchor-image coordinates in the new cameras. Never delete a measurement.
int polish(const Model& z,State& v){
    int count=0;
    for(size_t j=0;j<v.P.size();j++){
        if(v.u[j].z>1.0001e-6)continue;
        count++;
        auto& t=z.t[j];auto& a=v.c[t.k];
        double rho=v.u[j].z/v.L[t.p];Vec u{v.u[j].x,v.u[j].y,1};
        Vec start=u;
        auto err=[&](Vec p){
            double e=0;
            for(const auto& ob:t.m){
                const auto& c=v.c[ob.frame];
                Vec q=applyR(c.R,applyT(a.R,p)+rho*(a.C-c.C));
                if(!(q.z>0))return inf;
                double x=q.x/q.z-ob.meas.x,y=q.y/q.z-ob.meas.y;
                e+=x*x+y*y;
            }
            return e;
        };
        for(int it=0;it<2;it++){
            double A=0,B=0,D=0,g=0,h=0;
            for(const auto& ob:t.m){
                const auto& c=v.c[ob.frame];
                Vec q=applyR(c.R,applyT(a.R,u)+rho*(a.C-c.C));
                for(int k=0;k<2;k++){
                    double m=(k?q.y:q.x)/q.z;
                    double r=m-(k?ob.meas.y:ob.meas.x);
                    Vec d=(1/q.z)*applyR(a.R,c.R[k]-m*c.R[2]);
                    A+=d.x*d.x;B+=d.x*d.y;D+=d.y*d.y;
                    g+=r*d.x;h+=r*d.y;
                }
            }
            double det=A*D-B*B;
            if(!(det>0))break;
            u.x+=(B*h-D*g)/det;u.y+=(B*g-A*h)/det;
        }
        if(err(u)<err(start)){
            v.u[j].x=u.x;v.u[j].y=u.y;
            v.P[j]=a.C+(1/rho)*applyT(a.R,u);
        }
    }
    return count;
}
Trace repair(const Model& z,const State& init,bool fix,bool linearAnchor){
    if(!z.mono())throw std::runtime_error("mono only");
    auto start=Clock::now();Profile sys(z);Trace t;
    State s=init,v=init;vector<Vec> p(z.t.size());
    double mu=0;t.init=t.final=loss(z,s,false);
    while(t.systems<40){
        t.systems++;
        bool ok=buildWorld<false>(z,s,sys,mu)&&sys.factor(z,mu);
        double old=t.final;
        if(ok){
            double* ptr=sys.back.data();
            for(size_t j=0;j<z.t.size();j++){
                const auto& tr=z.t[j];int n=6*(tr.b+1);
                PointBlock a(ptr,n);
                p[j]=a.back(sys.g.data()+6*tr.p);ptr+=9+3*(n+1);
            }
            for(int k=0;k<9;k++){
                t.tests++;
                double alpha=std::ldexp(1.,-k);
                if(!update(z,s,sys.g,p,linearAnchor?Bounded:Shift,alpha,v))continue;
                if(linearAnchor&&!v.local(z))continue;
                if(fix)t.changed+=polish(z,v);
                double cost=loss(z,v,false);
                if(cost<old){
                    std::swap(s,v);t.final=cost;t.accepted++;
                    if(!s.local(z))throw std::runtime_error("chart lost");
                    break;
                }
            }
        }
        if(t.final<old){
            if(old-t.final<=1e-7*old)break;
            mu=mu<1e-13?0:mu*.15;
        }else{
            mu=mu==0?1e-9:10*mu;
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
