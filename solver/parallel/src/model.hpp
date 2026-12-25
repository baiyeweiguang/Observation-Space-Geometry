#pragma once
#include "../../previous/baseline/world.hpp"
#include <chrono>
#include <omp.h>
#include <iomanip>
#include <sstream>
#include <string>
#include <numeric>
using namespace classical;
namespace testba {
using std::max;
constexpr double inf=std::numeric_limits<double>::infinity();
using Rot=std::array<Vec,3>;
Vec at(const double *x){return {x[0],x[1],x[2]};}
void put(double *y,Vec x){y[0]=x.x;y[1]=x.y;y[2]=x.z;}
Vec applyR(const Rot& M,Vec u){return {dot(M[0],u),dot(M[1],u),dot(M[2],u)};}
Vec applyT(const Rot& M,Vec u){return u.x*M[0]+u.y*M[1]+u.z*M[2];}
Rot multiply(const Rot& A,const Rot& B){return {applyT(B,A[0]),applyT(B,A[1]),applyT(B,A[2])};}
Rot ortho(Rot M){
    auto unit=[](Vec v){return (1/std::sqrt(dot(v,v)))*v;};
    M[0]=unit(M[0]);M[2]=unit(cross(M[0],M[1]));M[1]=cross(M[2],M[0]);
    return M;
}
Rot transpose(const Rot& A){return {applyR(A,{1,0,0}),applyR(A,{0,1,0}),applyR(A,{0,0,1})};}
Rot rotate(const Rot& A,Vec w){
    Rot U{turn(-.5*w,{1,0,0}),turn(-.5*w,{0,1,0}),turn(-.5*w,{0,0,1})};
    return multiply(U,A);
}
struct Camera {Rot R;Vec C;};
struct Edge {Rot A;Vec d;double s;};
struct Mark {int frame;Vec meas;};
struct Track {vector<Mark> m;int p=0,k=0,b=0;};
struct Model {
    int n=0,axis=0,span=0,marks=0;
    double B=0,base=0;
    vector<Track> t;
    bool mono()const{return B==0;}
    double axisVal(Vec a)const{return axis==0?a.x:a.z;}
    Vec embed(double x,double y)const{return axis==0?Vec{0,x,y}:Vec{x,y,0};}
    // A monocular point is scaled by the length component of its first edge.
    Vec dir(Vec v)const{return mono()?(1/axisVal(v))*v:v;}
};
struct State {
    vector<Camera> c;
    vector<Vec> P,u;
    vector<Edge> e;
    V L;
    bool local(const Model& z) {
        e.resize(z.n-1);L.resize(e.size());u.resize(P.size());
        for(int i=0;i<z.n-1;i++){
            Vec v=applyR(c[i].R,c[i+1].C-c[i].C);
            L[i]=z.mono()?z.axisVal(v):1.;
            if(!(L[i]>1e-10))return false;
            e[i]={ortho(multiply(c[i+1].R,transpose(c[i].R))),z.dir(v),1};
            if(i)e[i-1].s=L[i]/L[i-1];
        }
        for(size_t j=0;j<P.size();j++){
            auto& tr=z.t[j];auto& a=c[tr.k];
            Vec q=applyR(a.R,P[j]-a.C);
            if(!(q.z>1e-10))return false;
            u[j]=(1/q.z)*Vec{q.x,q.y,L[tr.p]};
        }
        return true;
    }
    bool global(const Model& z){
        L[0]=z.base;
        for(int i=0;i<z.n-1;i++){
            if(i)L[i]=L[i-1]*e[i-1].s;
            const auto& a=c[i];
            if(!(L[i]>1e-10&&std::isfinite(L[i])))return false;
            c[i+1]={ortho(multiply(e[i].A,a.R)),a.C+L[i]*applyT(a.R,e[i].d)};
        }
        int bad=0;
        #pragma omp parallel for reduction(|:bad) if(u.size()>4096)
        for(size_t j=0;j<u.size();j++){
            auto& tr=z.t[j];auto& a=c[tr.k];
            if(!(u[j].z>1e-10)){bad=1;continue;}
            P[j]=a.C+(L[tr.p]/u[j].z)*applyT(a.R,{u[j].x,u[j].y,1});
        }
        return !bad;
    }
};
void read(std::istream& f,Model& z,State& s){
    int m; f>>z.n>>m>>z.B>>z.axis;
    if(!f||z.n<3||m<1||z.B<0||(z.axis!=0&&z.axis!=2))throw std::runtime_error("header");
    auto vec=[&](){Vec v; f>>v.x>>v.y>>v.z;return v;};
    s.c.resize(z.n);s.P.resize(m);z.t.resize(m);
    for(auto& c:s.c){for(auto& r:c.R)r=vec();c.C=vec();}
    for(int j=0;j<m;j++){
        auto& t=z.t[j];int k;f>>k;if(!f||k<2)throw std::runtime_error("length");
        s.P[j]=vec(); t.m.resize(k);int prev=-1;
        for(auto& r:t.m){
            f>>r.frame;r.meas=vec();
            if(!f||r.frame<=prev||r.frame>=z.n)throw std::runtime_error("frame");
            prev=r.frame;
        }
        t.p=t.m.front().frame;t.k=t.m[k/2].frame;t.b=t.m.back().frame-t.p;
        z.span=max(z.span,t.b+1);z.marks+=k;
    }
    if(!s.local(z))throw std::runtime_error("bad start");
    z.base=s.L[0];
}
// Track geometry and derivatives, in consecutive six-scalar blocks.
// Relative rotations use left Cayley increments. All image rows here use (u,v,uR).
struct Scratch{
    vector<Vec> q;
    V a,dl,J;
    explicit Scratch(int b):q(b),a(b),dl(b),J(6*b+3){}
    void forward(const Track& t,const State& s,Vec x){
        int m=t.k-t.p;
        a[0]=1;for(int i=1;i<t.b;i++)a[i]=a[i-1]*s.e[t.p+i-1].s;
        q[m]={x.x,x.y,1};
        for(int i=m;i<t.b;i++){
            auto& u=s.e[t.p+i];
            q[i+1]=applyR(u.A,q[i]-(x.z*a[i])*u.d);
        }
        for(int i=m-1;i>=0;i--){
            auto& u=s.e[t.p+i];
            q[i]=applyT(u.A,q[i+1])+(x.z*a[i])*u.d;
        }
    }
    // Differentiate a single projection backwards along the path to its anchor.
    void relative(const Model& z,const Track& t,const State& s,Vec x,int f,Vec v,double dh,int n){
        int m=t.k-t.p,hi=max(f,m);
        std::fill_n(J.data(),n,0.);
        std::fill_n(dl.data(),hi,0.);
        const int step=f>m?1:-1;
        for(int i=f;i!=m;i-=step){
            int l=i-(step==1);
            auto& e=s.e[t.p+l];
            Vec left=v;
            if(step==-1)v=applyR(e.A,v);
            Vec w=step*cross(q[l+1],v);
            if(step==1)v=applyT(e.A,v);
            Vec g=(-step*a[l])*(step==1?v:left);
            double *d=J.data()+6*l;
            put(d,w);
            if(z.mono()){
                d[3]=x.z*(z.axis==0?g.y:g.x);
                d[4]=x.z*(z.axis==0?g.z:g.y);
            }else put(d+3,x.z*g);
            dh+=dot(g,e.d);
            dl[l]=x.z*dot(g,e.d);
        }
        if(z.mono()){
            double sum=0;
            for(int l=hi-1;l>0;--l){
                sum+=dl[l];
                J[6*l-1]=sum/s.e[t.p+l-1].s;
            }
        }
        put(J.data()+n,{v.x,v.y,dh});
    }
};
double loss(const Model& z,const State& s,bool rel){
    if(!rel){
        const int shards=32;
        double terms[shards]={};
        #pragma omp parallel for schedule(static) if(s.P.size()>4096)
        for(int b=0;b<shards;b++){
            double e=0;
            for(size_t j=s.P.size()*b/shards;j<s.P.size()*(b+1)/shards;++j){
                for(const auto& ob:z.t[j].m){
                    const auto& c=s.c[ob.frame];Vec y=applyR(c.R,s.P[j]-c.C);
                    if(!(y.z>1e-10)){e=inf;continue;}
                    double x=y.x/y.z-ob.meas.x,v=y.y/y.z-ob.meas.y;
                    e+=x*x+v*v;
                    if(!z.mono()){double r=(y.x-z.B)/y.z-ob.meas.z;e+=r*r;}
                }
            }
            terms[b]=e;
        }
        return std::accumulate(terms,terms+shards,0.);
    }
    double E=0;Scratch w(z.span);
    for(size_t j=0;j<s.P.size();j++){
        const auto& t=z.t[j];
        if(rel){
            if(!(s.u[j].z>1e-10))return inf;
            w.forward(t,s,s.u[j]);
        }
        for(auto& ob:t.m){
            Vec y;
            if(rel)y=w.q[ob.frame-t.p];
            else{const auto& c=s.c[ob.frame];y=applyR(c.R,s.P[j]-c.C);}
            if(!(y.z>1e-10))return inf;
            double d=y.x/y.z-ob.meas.x,e=y.y/y.z-ob.meas.y;
            E+=d*d+e*e;
            if(!z.mono()){
                double b=(y.x-z.B*(rel?s.u[j].z:1.))/y.z-ob.meas.z;
                E+=b*b;
            }
        }
    }
    return E;
}
} // namespace testba
