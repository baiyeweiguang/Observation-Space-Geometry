#pragma once
#include "model.hpp"
namespace testba {
// A band with lower storage. The half-bandwidth is determined from the input.
struct System{
    int n,w;
    V h,r,diag,blocks;
    System(int m,int b,size_t cap):n(m),w(b),h(n*w),r(n),diag(n),blocks(cap){}
    void clear(){
        for(auto* x:{&h,&r,&diag,&blocks})std::fill(x->begin(),x->end(),0.);
    }
    bool factor(double mu,bool rel,const Model& z){
        for(int i=0;i<n;i++){
            bool fixed=!rel&&(i<6||(z.mono()&&i==9+z.axis));
            auto* a=h.data()+i*w;
            a[0]+=fixed?1:mu*max(diag[i],1e-14);
            for(int d=std::min(i,w-1);d>=0;--d){
                double t=a[d];auto* b=a-d*w;
                for(int j=d+1;j<=std::min(i,w-1);j++)t-=a[j]*b[j-d];
                if(!d){
                    if(!(t>0))return false;
                    a[0]=std::sqrt(t);
                }else a[d]=t/b[0];
            }
            double v=-r[i];
            for(int d=1;d<=std::min(i,w-1);d++)v-=a[d]*r[i-d];
            r[i]=v/a[0];
        }
        for(int i=n-1;i>=0;i--){
            double v=r[i];
            for(int d=1;d<=std::min(n-i-1,w-1);d++)v-=h[(i+d)*w+d]*r[i+d];
            r[i]=v/h[i*w];
        }
        return true;
    }
};
int width(const Model& z,const Track& t,bool rel){return rel?6*t.b-int(z.mono()):6*(t.b+1);}
size_t sizeOfBlocks(const Model& z,bool rel){
    size_t sum=0;
    for(auto& t:z.t)sum+=9+3*(width(z,t,rel)+1);
    return sum;
}
struct PointBlock{
    double *H,*Q;
    int n,k;
    PointBlock(double *p,int dim):H(p),Q(p+9),n(dim),k(dim+1){}
    double* row(int i){return Q+i*k;}
    void add(const double *d,const double *g,int first,int last,double res,int o,System& sys){
        for(int l=0;l<3;l++){
            double v=d[l],*q=row(l);
            q[n]+=v*res;
            for(int j=0;j<=l;j++)H[3*l+j]+=v*d[j];
            for(int j=first;j<last;j++)q[j]+=v*g[j];
        }
        for(int i=first;i<last;i++){
            double a=g[i];int p=o+i;
            sys.r[p]+=a*res;sys.diag[p]+=a*a;
            double *t=sys.h.data()+p*sys.w;
            for(int j=first;j<=i;j++)t[i-j]+=a*g[j];
        }
    }
    bool eliminate(int o,double mu,System& sys){
        for(int i=0;i<3;i++)H[4*i]+=mu*max(H[4*i],1e-14);
        for(int i=0;i<3;i++){
            double d=H[4*i];
            for(int j=0;j<i;j++)d-=H[3*i+j]*H[3*i+j];
            if(!(d>0))return false;
            H[4*i]=std::sqrt(d);
            for(int j=i+1;j<3;j++){
                double a=H[3*j+i];
                for(int l=0;l<i;l++)a-=H[3*j+l]*H[3*i+l];
                H[3*j+i]=a/H[4*i];
            }
            double* u=row(i);
            for(int l=0;l<i;l++){
                double *v=row(l);
                for(int j=0;j<k;j++)u[j]-=H[3*i+l]*v[j];
            }
            for(int j=0;j<k;j++)u[j]/=H[4*i];
        }
        auto *a=row(0),*b=row(1),*c=row(2);
        for(int i=0;i<n;i++){
            sys.r[o+i]-=a[i]*a[n]+b[i]*b[n]+c[i]*c[n];
            auto* t=sys.h.data()+(o+i)*sys.w;
            for(int j=0;j<=i;j++)t[i-j]-=a[i]*a[j]+b[i]*b[j]+c[i]*c[j];
        }
        return true;
    }
    Vec back(const double* g){
        double v[3];
        for(int i=2;i>=0;i--){
            double* q=row(i);double a=-q[n];
            for(int j=0;j<n;j++)a-=q[j]*g[j];
            for(int j=i+1;j<3;j++)a-=H[j*3+i]*v[j];
            v[i]=a/H[4*i];
        }
        return at(v);
    }
};
bool normal(const Model& z,const State& s,bool rel,double mu,System& sys,vector<Vec>& step){
    sys.clear(); Scratch w(z.span);
    double* storage=sys.blocks.data();
    for(size_t j=0;j<z.t.size();j++){
        const auto& t=z.t[j];int n=width(z,t,rel),o=t.p*6;
        PointBlock M(storage,n);
        storage+=9+3*(n+1);
        if(rel)w.forward(t,s,s.u[j]);
        for(auto& ob:t.m){
            int i=ob.frame,f=i-t.p;
            Vec a=rel?w.q[f]:applyR(s.c[i].R,s.P[j]-s.c[i].C);
            double y[3];put(y,ob.meas);
            for(int d=0;d<(z.mono()?2:3);d++){
                double u=(d==1?a.y:a.x-(d==2?z.B*(rel?s.u[j].z:1.):0))/a.z;
                Vec v=(1/a.z)*Vec{double(d!=1),double(d==1),-u};
                if(rel){
                    w.relative(z,t,s,s.u[j],f,v,d==2?-z.B/a.z:0,n);
                    int last=(i==t.k)?0:6*(max(i,t.k)-t.p)-int(z.mono());
                    M.add(w.J.data()+n,w.J.data(),0,last,u-y[d],o,sys);
                }else{
                    Vec h=applyT(s.c[i].R,v);
                    double p[3];put(p,h);
                    double *row=w.J.data()+6*f;
                    put(row,cross(a,v));put(row+3,-1*h);
                    if(i==0)std::fill_n(row,6,0.);
                    if(i==1&&z.mono())row[3+z.axis]=0;
                    M.add(p,w.J.data(),6*f,6*f+6,u-y[d],o,sys);
                }
            }
        }
        if(!M.eliminate(o,mu,sys))return false;
    }
    if(!sys.factor(mu,rel,z))return false;
    storage=sys.blocks.data();
    for(size_t j=0;j<z.t.size();j++){
        const auto& t=z.t[j];int n=width(z,t,rel);
        PointBlock M(storage,n);
        step[j]=M.back(sys.r.data()+6*t.p);
        storage+=9+3*(n+1);
    }
    return true;
}
} // namespace testba
