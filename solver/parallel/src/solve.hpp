#pragma once
#include "normal.hpp"
#include <fstream>
namespace testba {
enum Method {WorldStep,Search,LocalPoint,Transport,Direct,LM,Clipped,Shift,Bounded};
const char* names[]={"World","Search","Anchor","Transport","Relative","LM","ClipRel","ClipMix","ClipPt"};
// Pull a world tangent vector back to edge and point coordinates, then
// add there. The derivative at alpha = 0 agrees with the original tangent.
bool update(const Model& z,const State& s,const V& g,const vector<Vec>& p,
            Method way,double alpha,State& v,bool centered=false){
    auto rot=[&](int i){return at(g.data()+6*i);};
    auto tr=[&](int i){return at(g.data()+6*i+3);};
    bool guard=way>=Clipped;
    if(way==Clipped)way=Direct;
    if(way==Shift)way=Transport;
    if(way==Bounded)way=LocalPoint;
    constexpr double floorH=1.e-6;
    if(way==Direct){
        for(int i=0;i<z.n-1;i++){
            auto& b=v.e[i];auto& u=s.e[i];auto* t=g.data()+6*i;
            b.A=rotate(u.A,alpha*at(t));
            b.d=u.d+alpha*(z.mono()?z.embed(t[3],t[4]):at(t+3));
            if(z.mono()&&i<z.n-2){
                b.s=u.s+alpha*t[5];
                if(!(b.s>1e-10))return false;
            }
        }
        for(size_t j=0;j<p.size();j++){
            v.u[j]=s.u[j]+alpha*p[j];
            if(guard)v.u[j].z=max(v.u[j].z,floorH);
        }
        return true;
    }
    if(way!=Transport){
        for(int i=0;i<z.n;i++)v.c[i]={rotate(s.c[i].R,alpha*rot(i)),s.c[i].C+alpha*tr(i)};
        if(way!=LocalPoint){
            #pragma omp parallel for if(p.size()>4096)
            for(size_t j=0;j<p.size();j++)v.P[j]=s.P[j]+alpha*p[j];
            return true;
        }
    }
    V r(s.e.size());
    if(way==Transport){
        // r_i = delta log L_i
        for(int i=0;i<z.n-1;i++){
            const auto& b=s.e[i];auto& a=v.e[i];
            a.A=rotate(b.A,alpha*(rot(i+1)-applyR(b.A,rot(i))));
            Vec dv=cross(rot(i),b.d)+(1/s.L[i])*applyR(s.c[i].R,tr(i+1)-tr(i));
            r[i]=z.mono()?z.axisVal(dv):0.;
            a.d=b.d+alpha*(dv-r[i]*b.d);
            if(i>0)v.e[i-1].s=s.e[i-1].s*(1+alpha*(r[i]-r[i-1]));
        }
    }
    int invalid=0;
    #pragma omp parallel for reduction(|:invalid) if(p.size()>4096)
    for(size_t j=0;j<p.size();j++){
        const auto& t=z.t[j];int k=t.k;
        const auto& c=s.c[k];
        Vec q=applyR(c.R,s.P[j]-c.C),dq=cross(rot(k),q)+applyR(c.R,p[j]-tr(k));
        double iz=1/q.z;
        Vec du=iz*Vec{dq.x-q.x*iz*dq.z,dq.y-q.y*iz*dq.z,-iz*dq.z};
        if(way==Transport){
            du.z=s.u[j].z*(r[t.p]-iz*dq.z);
            double a=alpha;
            if(centered){
                // Derivative of the normalized homogeneous depth in the point
                // variables at fixed poses. This retraction agrees to first order.
                Vec tangent=applyT(c.R,{du.x,du.y,0.});
                double mean=0;
                for(const auto& m:t.m){
                    auto& cam=s.c[m.frame];
                    Vec y=tangent+(du.z/s.L[t.p])*(c.C-cam.C);
                    mean+=q.z*dot(cam.R[2],y)/dot(cam.R[2],s.P[j]-cam.C);
                }
                double d=1.-alpha*mean/t.m.size();
                if(!(d>1.e-10)){invalid=1;continue;}
                a=alpha/d;
            }
            v.u[j]=s.u[j]+a*du;
            if(guard)v.u[j].z=max(v.u[j].z,floorH);
        }else{
            Vec w=iz*Vec{q.x,q.y,1}+alpha*du;
            if(guard)w.z=max(w.z,floorH);
            if(!(w.z>1e-10)){invalid=1;continue;}
            v.P[j]=v.c[k].C+(1/w.z)*applyT(v.c[k].R,{w.x,w.y,1});
        }
    }
    if(invalid)return false;
    return way!=Transport||v.global(z);
}
using Clock=std::chrono::steady_clock;
double millis(Clock::time_point t){return std::chrono::duration<double,std::milli>(Clock::now()-t).count();}
struct Result{
    int steps=0,solves=0,tests=0;
    double E0=0,E=0,final=0,ms=0,sysms=0,first=inf;
    size_t bytes=0;
};
Result solve(const Model& z,const State& init,Method way,double goal,int cap,bool trace=false,const std::string& dump="",double stop=2e-13){
    auto start=Clock::now();
    Result r;
    bool rel=way==Direct||way==Clipped;
    State s=init,v=init;
    int trim=rel?(6+int(z.mono())):0;
    System sys(6*z.n-trim,6*z.span-trim,sizeOfBlocks(z,rel));
    r.bytes=(sys.h.size()+sys.blocks.size()+2*sys.r.size())*sizeof(double);
    vector<Vec> p(z.t.size());
    r.E=r.E0=loss(z,s,rel);
    if(!std::isfinite(r.E0))throw std::runtime_error("initial loss");
    double mu=way==LM?1e-4:0;
    while(r.E>goal&&r.solves<cap){
        double old=r.E;
        ++r.solves;
        auto loop=Clock::now();
        bool ok=normal(z,s,rel,mu,sys,p);
        r.sysms+=millis(loop);
        int trials=way==WorldStep||way==LM?1:9;
        if(ok)for(int k=0;k<trials;k++){
            ++r.tests;
            double alpha=std::ldexp(1.,-k);
            double E=update(z,s,sys.r,p,way,alpha,v)?loss(z,v,rel):inf;
            if(r.solves==1&&k==0)r.first=E;
            if(trace)std::cerr<<names[way]<<" "<<r.solves<<" "<<mu<<" "<<alpha<<" "<<old<<" "<<E<<"\n";
            if(E<old){
                r.E=E;std::swap(s,v);++r.steps;
                if((way==Transport||way==Shift)&&!s.local(z))throw std::runtime_error("chart lost");
                break;
            }
        }
        if(r.E<old){
            if((old-r.E)<=stop*old)break;
            mu=mu<1e-13?0:.15*mu;
        }else{
            mu=mu==0?1e-9:10*mu;
            if(mu>1e4)break;
        }
    }
    if(rel&&!s.global(z))throw std::runtime_error("relative reconstruction");
    r.ms=millis(start);
    r.final=loss(z,s,false);
    if(!std::isfinite(r.final)||std::abs(r.final-r.E)>2e-7*max(1e-8,r.E))
        throw std::runtime_error("world replay failed");
    if(!dump.empty()){
        std::ofstream file(dump+"-"+names[way]+".txt");
        file<<std::setprecision(17);
        for(const auto& a:s.c)file<<a.C.x<<" "<<a.C.y<<" "<<a.C.z<<"\n";
        if(!file)throw std::runtime_error("camera output failed");
    }
    return r;
}
} // namespace testba
