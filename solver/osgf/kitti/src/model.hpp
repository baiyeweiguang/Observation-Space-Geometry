#pragma once
#include "vector.hpp"
#include <memory>
#include <omp.h>
#include <iomanip>
#include <string>
#include <numeric>
using namespace stereo_math;
namespace stereo {
using std::max;
constexpr double inf=std::numeric_limits<double>::infinity();
using Rot=std::array<Vec,3>;
Vec at(const double *x){return {x[0],x[1],x[2]};}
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
    int n=0,span=0,marks=0;
    double B=0,base=0;
    vector<Track> t;
};
// Point arrays are either filled by the reader, or written by disjoint
// workers in the trial kernel. Avoid serial zero-filling or copying two
// complete trial states. Copy and push_back still initialize their elements.
template<typename T>
struct OverwriteAllocator : std::allocator<T> {
    template<class U> struct rebind {using other=OverwriteAllocator<U>;};
    template<class U> void construct(U* p){::new(static_cast<void*>(p)) U;}
    template<class U, class... X> void construct(U* p,X&&... x){
        ::new(static_cast<void*>(p)) U(std::forward<X>(x)...);
    }
};
struct State {
    vector<Camera> c;
    vector<Vec,OverwriteAllocator<Vec>> P,u;
    vector<Edge> e;
    V L;
    bool local(const Model& z) {
        e.resize(z.n-1);L.resize(e.size());u.resize(P.size());
        for(int i=0;i<z.n-1;i++){
            Vec v=applyR(c[i].R,c[i+1].C-c[i].C);
            L[i]=1.;
            if(!(L[i]>1e-10))return false;
            e[i]={ortho(multiply(c[i+1].R,transpose(c[i].R))),v,1};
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
        #pragma omp parallel for reduction(|:bad) if(u.size()>60000)
        for(size_t j=0;j<u.size();j++){
            auto& tr=z.t[j];auto& a=c[tr.k];
            if(!(u[j].z>1e-10)){bad=1;continue;}
            P[j]=a.C+(L[tr.p]/u[j].z)*applyT(a.R,{u[j].x,u[j].y,1});
        }
        return !bad;
    }
};
double loss(const Model& z,const State& s){
    const int shards=32;
    double terms[shards]={};
    #pragma omp parallel for schedule(static) if(z.marks>=30000)
    for(int b=0;b<shards;b++){
        double e=0;
        for(size_t j=s.P.size()*b/shards;j<s.P.size()*(b+1)/shards;++j){
            for(const auto& ob:z.t[j].m){
                const auto& c=s.c[ob.frame];Vec y=applyR(c.R,s.P[j]-c.C);
                if(!(y.z>1e-10)){e=inf;continue;}
                double x=y.x/y.z-ob.meas.x,v=y.y/y.z-ob.meas.y;
                e+=x*x+v*v;
                double r=(y.x-z.B)/y.z-ob.meas.z;e+=r*r;
            }
        }
        terms[b]=e;
    }
    return std::accumulate(terms,terms+shards,0.);
}
} // namespace stereo
