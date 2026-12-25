#pragma once
#include "completion.hpp"
// Local optimization of a scalar reweighted reprojection loss.
// No matrix of residual derivatives or normal equations is formed.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <stdexcept>
#include <limits>
#include <vector>
namespace dualba {
using std::array;
using std::vector;
using V=vector<double>;
using Five=array<double,5>;
using Obs=array<double,6>;
struct Vec { double x,y,z; };
inline Vec operator+(Vec a,Vec b) {return {a.x+b.x,a.y+b.y,a.z+b.z};}
inline Vec operator-(Vec a,Vec b) {return {a.x-b.x,a.y-b.y,a.z-b.z};}
inline Vec operator*(double s,Vec a) {return {s*a.x,s*a.y,s*a.z};}
inline double dot(Vec a,Vec b){return a.x*b.x+a.y*b.y+a.z*b.z;}
inline Vec cross(Vec a,Vec b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
inline Vec turn(Vec a,Vec u) {
    double w=dot(a,a);
    return (1/(1+w))*((1-w)*u+2*dot(a,u)*a+2*cross(a,u));
}
inline Vec pixel(Vec u,const double* o,double& E) {
    double x=u.x/u.z, y=u.y/u.z, dx=x-o[0], dy=y-o[1];
    E+=dx*dx+dy*dy;
    return (2/u.z)*Vec{dx,dy,-(x*dx+y*dy)};
}
inline double infnorm(const V& x){
    double v=0;
    for(double t:x) v=std::max(v,std::abs(t));
    return v;
}
inline double dot(const V& x,const V& y){
    double v=0;
    for(size_t j=0;j<x.size();++j)v+=x[j]*y[j];
    return v;
}
struct Local {
    vector<Obs> obs;
    int n;
    V x,B;
    Completed compact;
    // memory=-1 uses the block completion.
    // memory=0 keeps a dense local inverse.
    int memory;
    long long calls=0,steps=0;
    double gradnorm=0;
    bool blocked=false;
    explicit Local(vector<Obs> measurements,int mem=0):obs(std::move(measurements)),n(11+3*obs.size()),
        x(n),B(mem ? n : size_t(n)*n),memory(mem){
        if(mem!=0 && mem!=-1) throw std::invalid_argument("Unknown model");
        if(obs.empty()) throw std::invalid_argument("Empty stage");
        x[10]=1;
        for(int j=0;j<(int)obs.size();j++){
            const auto& y=obs[j];
            x[11+3*j]=y[2]; x[12+3*j]=y[3];
            x[13+3*j]=std::max(0.02,(y[0]-y[4])/2);
        }
        reset();
    }
    void reset(){
        std::fill(B.begin(),B.end(),0);
        for(int j=0;j<n;j++)
            B[memory ? j : j*n+j]=j>=11 ? 0.2 : ((j<10 && j%5<3)?0.06:1.)/obs.size();
        if(memory<0)compact.reset(B);
    }
    // Pairs of potentials use the same physical edge coordinate on both sides.
    double eval(const V& X,const Five& L,const Five& R,V& g) const {
        const double bad=std::numeric_limits<double>::infinity();
        std::fill(g.begin(),g.end(),0);
        const double s=X[10];
        if(!(s>1e-10))return bad;
        Vec a{-X[0],-X[1],-X[2]},b{1,X[3],X[4]};
        Vec d{X[5],X[6],X[7]},e{1,X[8],X[9]};
        double E=0;
        for(int j=0;j<(int)obs.size();j++){
            int i=11+3*j;
            double h=X[i+2];
            if(!(h>1e-10))return bad;
            Vec w{X[i],X[i+1],1},z=turn(a,w),l=z+h*b, v=w-s*h*e, r=turn(d,v);
            if(!(l.z>1e-10 && r.z>1e-10))return bad;
            const double* o=obs[j].data();
            Vec u=pixel(l,o,E);
            Vec m=pixel(w,o+2,E);
            Vec t=pixel(r,o+4,E);
            Vec lbar=turn(-1*a,u), vbar=turn(-1*d,t);
            Vec ga=-0.5*cross(w+z,u+lbar),gd=0.5*cross(v+r,t+vbar);
            g[0]+=ga.x;g[1]+=ga.y;g[2]+=ga.z;
            g[3]+=h*u.y;g[4]+=h*u.z;
            g[5]+=gd.x;g[6]+=gd.y;g[7]+=gd.z;
            g[8]-=s*h*vbar.y;g[9]-=s*h*vbar.z;
            g[10]-=h*dot(e,vbar);
            Vec q=lbar+m+vbar;
            g[i]=q.x;g[i+1]=q.y;g[i+2]=dot(b,u)-s*dot(e,vbar);
        }
        for(int j=0;j<5;j++) {
            E+=L[j]*X[j]-R[j]*X[5+j];
            g[j]+=L[j]; g[5+j]-=R[j];
        }
        return E;
    }
    void apply(const V& v,V& out) const {
        if(memory<0){compact.apply(v,out);return;}
        for(int i=0;i<n;i++){
            double t=0;
            for(int j=0;j<n;j++) t+=B[n*i+j]*v[j];
            out[i]=t;
        }
    }
    void edge_metric(double block[5][5],int start) const {
        if(memory<0) {
            for(int j=0;j<5;j++)for(int i=j;i<5;i++)
                block[i][j]+=compact.core[(start+i)*11+start+j];
            return;
        }
        for(int j=0;j<5;j++)for(int i=j;i<5;i++)
            block[i][j]+=B[(i+start)*n+j+start];
    }
    double optimize(const Five& L,const Five& R,int limit,double tol) {
        V g(n),v(n),s(n),y(n),by(n),z(n),trial(n);
        double f=eval(x,L,R,g);
        if(!std::isfinite(f))throw std::runtime_error("Invalid local starting state");
        ++calls;blocked=false;
        for(int k=0;k<limit && infnorm(g)>tol;k++) {
            apply(g,v);
            double decrease=dot(g,v);
            if(!(decrease>0 && std::isfinite(decrease))){
                reset(); apply(g,v); decrease=dot(g,v);
            }
            bool accepted=false;
            double f2=0,alpha=1;
            for(int a=0;a<28;a++,alpha*=0.5) {
                for(int j=0;j<n;j++) z[j]=x[j]-alpha*v[j];
                f2=eval(z,L,R,trial); ++calls;
                if(!std::isfinite(f2))continue;
                if(f2<=f-1e-4*alpha*decrease ||
                     (f2<=f+3e-18*(1+std::abs(f)) && infnorm(trial)<0.95*infnorm(g))){
                    accepted=true;break;
                }
            }
            if(!accepted){blocked=true;break;}
            for(int j=0;j<n;j++){s[j]=z[j]-x[j]; y[j]=trial[j]-g[j];}
            f=f2; g.swap(trial);x.swap(z);++steps;
            double r=dot(y,s);
            if(r>1e-28 && r>1.e-10*std::sqrt(dot(y,y)*dot(s,s))){
                apply(y,by);
                double c=(r+dot(y,by))/(r*r);
                if(memory<0){compact.update(s,by,c,r);continue;}
                for(int i=0;i<n;i++){
                    double u=c*s[i]-by[i]/r,t=s[i]/r;
                    for(int j=0;j<n;j++) B[i*n+j]+=u*s[j]-t*by[j];
                }
            }
        }
        gradnorm=infnorm(g);
        return f;
    }
};
}
