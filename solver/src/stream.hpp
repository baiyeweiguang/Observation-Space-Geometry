#pragma once
#include "rays.hpp"
namespace testba {
struct Row12{double a[12];};
struct Front{
    alignas(64) double a[12][16];
    // Front columns 0:5 are the first edge, 5 its ratio, 6:11 the next edge, 11 the residual.
    template<int i,int end> inline void pivot(Row12* back){
        if constexpr(i<end){
            double d=a[i][i];if(!(d>0))throw std::runtime_error("camera pivot");
            double scale=1/d;back[i].a[i]=scale;
            for(int k=i+1;k<12;k++)back[i].a[k]=a[i][k]*scale;
            #pragma GCC unroll 11
            for(int j=i+1;j<12;j++){
                double v=a[i][j];
                #pragma GCC unroll 11
                for(int k=j;k<12;k++)a[j][k]-=v*back[i].a[k];
            }
            pivot<i+1,end>(back);
        }
    }
    // Solve with the stored normalized upper triangle and D inverse.
    template<int i,int end> static inline void apply(Row12* b,double* g){
        if constexpr(i<end){
            double h=g[i];
            #pragma GCC unroll 11
            for(int j=i+1;j<11;j++)g[j]-=h*b[i].a[j];
            b[i].a[11]=h*b[i].a[i];
            apply<i+1,end>(b,g);
        }
    }
    inline void load(const Fold& p,int ix,bool prev){
        #pragma GCC unroll 12
        for(int i=0;i<12;i++){
            #pragma GCC unroll 12
            for(int j=i;j<12;j++){
                double b=p.H[Fold::id(j,i)][ix];
                if(prev&&((i<5||i==11)&&(j<5||j==11)))b+=a[i==11?11:i+6][j==11?11:j+6];
                a[i][j]=b;
            }
        }
    }
    template<int i> inline static void solve6(const Row12* d,double* x){
        if constexpr(i>=0){
            double u=d[i].a[11];
            #pragma GCC unroll 11
            for(int k=i+1;k<11;k++)u+=d[i].a[k]*x[k];
            x[i]=-u;solve6<i-1>(d,x);
        }
    }
    static void solve(int n,Row12* B,double* x){
        int j=6*(n-1);
        for(int i=10;i>=6;--i){
            double u=B[j+i].a[11];
            for(int k=i+1;k<11;k++)u+=B[j+i].a[k]*x[j+k];
            x[j+i]=-u;
        }
        for(;j>=0;j-=6)solve6<5>(B+j,x+j);
    }
};
struct Batch{
    int start,size,first;
    Twin load(const vector<Edge>& e,int n)const{
        Twin u{};
        for(int k=0;k<lanes;k++){int i=std::min(n-1,start+k);u.put(k,e[i],e[i+1]);}
        return u;
    }
};
struct Times : Trace{
    double pack=0,move=0,finish=0,model=0;
    int refresh=0;
};
struct Packed {
    int n; // Number of triples
    vector<int> offset;
    vector<Batch> batch;
    std::unique_ptr<Pix[]> marks;
    std::unique_ptr<Rays[]> now,prop;
    int count=0;
    explicit Packed(const Model& z,const State& s):n(z.n-2),offset(n+1,0){
        if(z.axis!=0||!z.mono()||z.span!=3)throw std::runtime_error("requires lateral triples");
        int j=0;
        for(int i=0;i<n;i++){
            while(j<int(z.t.size())&&z.t[j].p==i){
                auto& t=z.t[j++];
                if(t.b!=2||t.m.size()!=3)throw std::runtime_error("incomplete triple");
            }
            offset[i+1]=j;
            if(offset[i]==j)throw std::runtime_error("empty triple");
        }
        if(j!=int(z.t.size()))throw std::runtime_error("unordered triple");
        for(int i=0;i<n;i+=lanes){
            int length=0;
            for(int k=i;k<std::min(n,i+lanes);k++)length=std::max(length,offset[k+1]-offset[k]);
            batch.push_back({i,length,count});count+=length;
        }
        marks.reset(new Pix[count]);now.reset(new Rays[count]);prop.reset(new Rays[count]);
        for(auto& b:batch)for(int h=0;h<b.size;h++){
            auto& m=marks[b.first+h];auto& x=now[b.first+h];
            m=Pix{};x=Rays{};
            for(int k=0;k<lanes;k++){
                int i=std::min(n-1,b.start+k);
                bool use=b.start+k<n&&offset[i]+h<offset[i+1];
                int a=use?offset[i]+h:offset[i];
                const auto& t=z.t[a];
                m.w[k]=use?1.:0.;
                insert(x,k,s.u[a]);
                for(int q=0;q<3;q++){
                    m.x[2*q][k]=t.m[q].meas.x;
                    m.x[2*q+1][k]=t.m[q].meas.y;
                }
            }
        }
    }
    void unpack(State& s)const{
        for(auto& b:batch)for(int h=0;h<b.size;h++){
            auto& x=now[b.first+h];
            for(int k=0;k<lanes&&b.start+k<n;k++){
                int i=b.start+k;
                if(offset[i]+h<offset[i+1])s.u[offset[i]+h]=pick(x,k);
            }
        }
    }
    double gradient(const vector<Edge>& e,Row12* B,double* step)const{
        std::fill_n(step,6*n+5,0.);
        Lane drop{};
        for(auto& b:batch){
            Twin u=b.load(e,n);
            Lane h[11]{};
            for(int k=b.first;k<b.first+b.size;k++){
                Jet j(u,marks[k],now[k]);
                Rays g{j.ex,j.ey,Lane{}};
                #pragma GCC unroll 4
                for(int i=0;i<4;i++)g=g+j.e[i]*j.B[i];
                Pinv G(j);
                Rays v=G.mul(g);
                drop+=marks[k].w*inner(v,g);
                #pragma GCC unroll 2
                for(int i=0;i<2;i++){
                    Lane a=marks[k].w*(j.e[i]-inner(v,j.B[i]));
                    Lane c=marks[k].w*(j.e[2+i]-inner(v,j.B[2+i]));
                    #pragma GCC unroll 5
                    for(int l=0;l<5;l++)h[l]+=a*j.l[i][l];
                    #pragma GCC unroll 6
                    for(int l=0;l<6;l++)h[l+5]+=c*j.r[i][l];
                }
            }
            for(int i=0;i<lanes&&b.start+i<n;i++)
                for(int l=0;l<11;l++)step[6*(b.start+i)+l]+=h[l][i];
        }
        for(int i=0;i<n;i++)Front::apply<0,6>(B+6*i,step+6*i);
        int last=6*(n-1);
        Front::apply<6,11>(B+last,step+last);
        double gain=total(drop);
        for(int j=0;j<6*n+5;j++)gain+=step[j]*B[j].a[11];
        Front::solve(n,B,step);
        return gain;
    }
    double assemble(const vector<Edge>& e,Fold* dest)const{
        Lane start{};
        for(size_t a=0;a<batch.size();a++){
            auto& b=batch[a];Twin g=b.load(e,n);
            Fold f{};
            for(int k=b.first;k<b.first+b.size;k++){
                Jet j(g,marks[k],now[k]);f.add(j,marks[k]);
                auto norm=[](Lane x){return x*x;};
                start+=marks[k].w*(norm(j.ex)+norm(j.ey)+norm(j.e[0])+norm(j.e[1])+norm(j.e[2])+norm(j.e[3]));
            }
            dest[a]=f;
        }
        return total(start);
    }
    double factor(const Fold* dest,Row12* B,double* step)const{
        Front work{};
        for(int i=0;i<n;i++){
            work.load(dest[i/lanes],i%lanes,i!=0);
            work.pivot<0,6>(B+6*i);
        }
        work.pivot<6,11>(B+6*(n-1));
        Front::solve(n,B,step);
        return work.a[11][11];
    }
    double updatePts(const vector<Edge>& e,const vector<Edge>& v,const double* step,double alpha){
        Lane loss{};
        for(auto& b:batch){
            Twin u=b.load(e,n),p=b.load(v,n);
            Lane d[11]{};
            for(int k=0;k<lanes;k++){
                const double* y=step+6*std::min(b.start+k,n-1);
                for(int i=0;i<11;i++)d[i][k]=y[i];
            }
            for(int j=b.first;j<b.first+b.size;j++){
                auto& r=marks[j];
                Jet J(u,r,now[j]);
                auto a=now[j]-fill(alpha)*pointStep(J,d);
                prop[j]=a;
                RaysPair rays(p,a);
                if(!positive(a.z)||!positive(rays.left.z)||!positive(rays.right.z))return inf;
                loss+=rays.error(r,a);
            }
        }
        return total(loss);
    }
};
inline bool edges(const vector<Edge>& e,vector<Edge>& v,const double* step,double alpha){
    for(int i=0;i<int(e.size());i++){
        auto& w=v[i];auto& a=e[i];auto r=step+i*6;
        w.A=rotate(a.A,alpha*at(r));
        w.d=a.d+alpha*Vec{0,r[3],r[4]};
        w.s=i+1<int(e.size())?a.s+alpha*r[5]:1;
        if(w.s<=1e-10)return false;
    }
    return true;
}
Times stream(const Model& z,const State& s,State* out=nullptr,bool debug=false,int policy=0){
    auto start=Clock::now();Times t;
    Packed p(z,s);
    State a;a.c.resize(z.n);a.c[0]=s.c[0];a.u.resize(z.t.size());a.P.resize(z.t.size());
    a.L.resize(z.n-1);a.e=s.e;
    vector<Edge> v(a.e.size());
    std::unique_ptr<Fold[]> data(new Fold[p.batch.size()]);
    std::unique_ptr<Row12[]> back(new Row12[6*p.n+5]);
    V step(6*p.n+5);
    bool reuse=false;int age=0;
    t.pack=millis(start);
    for(int it=0;it<30;it++){
        t.systems++;auto b=Clock::now();
        if(reuse){
            t.refresh++;age++;
            double gain=p.gradient(a.e,back.get(),step.data());
            t.build+=millis(b);b=Clock::now();t.model=t.final-gain;
            if(policy==2&&gain<=1e-7*t.final)break;
        }else{
            age=0;
            double base=p.assemble(a.e,data.get());
            if(!it)t.init=t.final=base;
            t.build+=millis(b);b=Clock::now();
            t.model=p.factor(data.get(),back.get(),step.data());t.linear+=millis(b);b=Clock::now();
        }
        double old=t.final;
        for(int l=0;l<9;l++){
            t.tests++;
            double alpha=std::ldexp(1.,-l);
            double next=edges(a.e,v,step.data(),alpha)?p.updatePts(a.e,v,step.data(),alpha):inf;
            if(next<old){
                std::swap(a.e,v);std::swap(p.now,p.prop);t.final=next;t.accepted++;
#ifdef RECORD_PATH
                p.unpack(a);
                if(!a.global(z))throw std::runtime_error("record state");
                recordStep(a);
#endif
                break;
            }
        }
        t.move+=millis(b);
        if(debug)std::cerr<<"iter "<<it<<" prev "<<old<<" model "<<t.model<<" next "<<t.final<<" rel "<<(old-t.final)/old<<"\n";
        if(reuse&&!(t.final<old)){reuse=false;continue;}
        if(t.final<=replayGoal||old-t.final<=old*1.e-7)break;
        reuse=policy!=0&&age<2&&old-t.final<.25*old;
    }
    auto b=Clock::now();
    p.unpack(a);if(!a.global(z))throw std::runtime_error("reconstruction");
    t.finish=millis(b);t.ms=millis(start);
    double E=loss(z,a,false);
    if(!(std::abs(E-t.final)<1.e-7*t.final))throw std::runtime_error("world score mismatch");
    t.final=E;if(out)*out=std::move(a);
    return t;
}
}
