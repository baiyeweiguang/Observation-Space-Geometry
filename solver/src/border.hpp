#pragma once
#include "stream.hpp"
#include "repair.hpp"
namespace testba {
// Consecutive camera envelope plus a small set of unsummed landmark columns.
// A large span or a gap can be carried by three auxiliary coordinates.
// Keeping the physical point instead of its camera clique changes only the order.
struct Border{
    int n,r=0,hub=-1;
    vector<int> first;
    vector<size_t> tail;
    vector<int> id;
    V g,d,h,back,crosses,aux,ag;
    explicit Border(const Model& z,int cutoff,bool collect=false,bool cached=true):n(6*z.n),first(n),tail(n),id(z.t.size(),-1),g(n),d(n){
        size_t mem=0;
        for(int i=0;i<n;i++)first[i]=i-i%6;
        for(size_t j=0;j<z.t.size();j++){
            const auto& t=z.t[j];
            if(t.b+1>cutoff||t.b+1!=int(t.m.size())){
                if(collect){
                    if(t.m.size()!=2||(hub>=0&&hub!=6*t.p))throw std::runtime_error("not a single return hub");
                    hub=6*t.p;r=6;id[j]=-2;mem+=48;
                }else{id[j]=r;r+=3;}
                continue;
            }
            int b=6*(t.p+t.b);
            for(int k=0;k<6;k++)first[b+k]=std::min(first[b+k],6*t.p);
            mem+=9+3*(6*(t.b+1)+1);
        }
        for(int i=n-2;i>=0;i--)first[i]=std::min(first[i],first[i+1]);
        size_t count=0;
        for(int i=0;i<n;i++){count+=i+1-first[i];tail[i]=count-1;}
        if(r>4096||count+size_t(n)*r>(size_t(1)<<28))throw std::runtime_error("large front");
        h.resize(count);if(cached)back.resize(mem);
        crosses.resize(size_t(n)*r);aux.resize(size_t(r)*r);ag.resize(r);
    }
    double* row(int i){return h.data()+tail[i];}
    double* X(int i){return crosses.data()+size_t(i)*r;}
    double* L(int j){return aux.data()+size_t(j)*r;}
    void clear(){
        for(auto p:{&g,&d,&h,&crosses,&aux,&ag})std::fill(p->begin(),p->end(),0.);
    }
    template<bool stereo> bool build(const Model& z,const State& s,double mu){
        clear();
        auto mem=back.data();
        for(size_t j=0;j<z.t.size();j++){
            auto& t=z.t[j];int k=id[j];
            if(k==-2){
                // Whiten just two 6-column blocks. Their cross term goes straight into the hub.
                int end=6*t.m[1].frame;
                std::fill_n(mem,48,0.);PointBlock B(mem,12);mem+=48;
                pixelBlock<stereo>(z,s.c[t.p],s.P[j],t.m[0],hub,*this,B);
                pixelBlock<stereo>(z,s.c[t.m[1].frame],s.P[j],t.m[1],end-6,*this,B);
                for(int l=0;l<3;l++){
                    B.H[4*l]+=mu*max(B.H[4*l],1.e-14);
                    double d0=B.H[4*l];
                    for(int q=0;q<l;q++)d0-=B.H[l*3+q]*B.H[l*3+q];
                    if(!(d0>0))return false;
                    B.H[4*l]=std::sqrt(d0);
                    for(int a=l+1;a<3;a++){
                        auto& v=B.H[3*a+l];
                        for(int q=0;q<l;q++)v-=B.H[a*3+q]*B.H[l*3+q];
                        v/=B.H[4*l];
                    }
                    auto u=B.row(l);
                    for(int q=0;q<l;q++)axpy(u,B.row(q),13,B.H[3*l+q]);
                    for(int q=0;q<13;q++)u[q]/=B.H[4*l];
                    for(int a=0;a<6;a++){
                        g[hub+a]-=u[a]*u[12];g[end+a]-=u[6+a]*u[12];
                        axpy(row(hub+a)-a,u,a+1,u[a]);
                        axpy(row(end+a)-a,u+6,a+1,u[a+6]);
                        axpy(X(end+a),u,6,u[a+6]);
                    }
                }
            }else if(k<0){
                int dim=6*(t.b+1);
                std::fill_n(mem,9,0.);
                PointBlock M(mem,dim);mem+=9+3*(dim+1);
                for(int q=0;q<3;q++)M.row(q)[dim]=0;
                for(auto& m:t.m)pixelBlock<stereo>(z,s.c[m.frame],s.P[j],m,6*t.p,*this,M);
                if(!(dim==18?eliminate<18>(M,*this,6*t.p,mu):eliminate<0>(M,*this,6*t.p,mu)))return false;
            }else{
                double block[30]{};
                PointBlock B(block,6);
                for(auto& m:t.m){
                    pixelBlock<stereo>(z,s.c[m.frame],s.P[j],m,6*m.frame,*this,B);
                    for(int a=0;a<6;a++)for(int l=0;l<3;l++)X(6*m.frame+a)[k+l]=B.row(l)[a];
                }
                for(int a=0;a<3;a++){
                    for(int b=0;b<=a;b++)L(k+a)[k+b]=block[3*a+b];
                    L(k+a)[k+a]+=mu*max(1.e-14,L(k+a)[k+a]);
                    ag[k+a]=B.row(a)[6];
                }
            }
        }
        if(hub>=0){
            // Retain one shared endpoint as six border unknowns. Transfer its row
            // to the border and leave independent identity pivots in its old slots.
            for(int i=0;i<n;i++){
                for(int j=first[i];j<=i;j++){
                    bool a=i>=hub&&i<hub+6,b=j>=hub&&j<hub+6;
                    if(!a&&!b)continue;
                    auto& v=row(i)[j-i];
                    if(a&&b)L(i-hub)[j-hub]=v;
                    else if(a)X(j)[i-hub]+=v;
                    else X(i)[j-hub]+=v;
                    v=double(i==j);
                }
            }
            for(int i=0;i<6;i++){
                int k=hub+i;bool fixed=k<6||(z.mono()&&k==9+z.axis);
                L(i)[i]+=fixed?1:mu*max(1.e-14,d[k]);
                ag[i]=g[k];g[k]=d[k]=0;
            }
        }
        return true;
    }
    static inline void axpy(double* __restrict__ y,const double* __restrict__ x,int k,double a){
        for(int i=0;i<k;i++)y[i]-=a*x[i];
    }
    template<bool large> bool factorize(const Model& z,double mu){
        for(int i=n-1;i>=0;i--){
            int l=first[i];int w=i-l;
            auto a=row(i)-w;
            bool fixed=i<6||(z.mono()&&i==9+z.axis);
            double v=a[w]+(fixed?1:mu*max(1.e-14,d[i]));
            if(!(v>0))return false;
            v=1./v;a[w]=v;
            double u=v*g[i];g[i]=u;
            for(int j=0;j<w;j++){
                double m=a[j];a[j]=v*m;
                axpy(row(l+j)-j,a,j+1,m);g[l+j]-=u*m;
                if constexpr(large)axpy(X(l+j),X(i),r,a[j]);
            }
            if constexpr(large){
                auto b=X(i);
                for(int j=0;j<r;j++){
                    double m=b[j];b[j]=m*v;
                    axpy(L(j),b,j+1,m);ag[j]-=u*m;
                }
            }
        }
        if constexpr(large){
            for(int i=r-1;i>=0;i--){
                auto a=L(i);
                if(!(a[i]>0))return false;
                double v=1./a[i],u=ag[i]*v;ag[i]=u;
                for(int j=0;j<i;j++){
                    double m=a[j];a[j]*=v;
                    axpy(L(j),a,j+1,m);ag[j]-=u*m;
                }
            }
            for(int i=0;i<r;i++){
                double x=ag[i];
                for(int j=0;j<i;j++)x+=L(i)[j]*ag[j];
                ag[i]=-x;
            }
        }
        for(int i=0;i<n;i++){
            double x=g[i];
            if constexpr(large)for(int j=0;j<r;j++)x+=X(i)[j]*ag[j];
            auto a=row(i);
            for(int j=first[i];j<i;j++)x+=a[j-i]*g[j];
            g[i]=-x;
        }
        return true;
    }
    #include "implicit.inc"
    bool factor(const Model& z,double mu){return r?factorize<true>(z,mu):factorize<false>(z,mu);}
    void points(const Model& z,vector<Vec>& p){
        if(hub>=0)std::copy_n(ag.data(),6,g.data()+hub);
        auto mem=back.data();
        for(size_t j=0;j<z.t.size();j++){
            if(id[j]==-2){
                double dx[12];std::copy_n(g.data()+hub,6,dx);
                std::copy_n(g.data()+6*z.t[j].m[1].frame,6,dx+6);
                PointBlock M(mem,12);mem+=48;p[j]=M.back(dx);
            }else if(id[j]>=0)p[j]=at(ag.data()+id[j]);
            else{
                const auto& t=z.t[j];
                int dim=6*(t.b+1);
                PointBlock M(mem,dim);mem+=9+3*(dim+1);
                p[j]=M.back(g.data()+6*t.p);
            }
        }
    }
};
Times ordered(const Model& z,const State& init,int L,Method rule,bool refit,State* out=nullptr,bool pcg=false,bool hub=false){
    auto start=Clock::now();Times t;
    Border B(z,L,hub);State s=init,v=init;vector<Vec> p(z.t.size());
    double mu=0;t.init=t.final=loss(z,s,false);
    t.pack=millis(start);t.k=pcg?0:B.r;
    while(t.systems<40){
        t.systems++;double old=t.final;auto b=Clock::now();
        bool ok=z.mono()?B.build<false>(z,s,mu):B.build<true>(z,s,mu);
        t.build+=millis(b);b=Clock::now();
        ok=ok&&(pcg?B.iterative(z,mu,t.k):B.factor(z,mu));
        t.linear+=millis(b);b=Clock::now();
        if(ok){
            B.points(z,p);
            for(int k=0;k<9;k++){
                t.tests++;
                if(!update(z,s,B.g,p,rule,std::ldexp(1.,-k),v))continue;
                if(refit)t.changed+=polish(z,v);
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
        if(t.final<old){
            if(old-t.final<=1e-7*old)break;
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
