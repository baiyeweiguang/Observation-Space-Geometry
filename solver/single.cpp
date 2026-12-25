#include <array>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <random>
#include <iostream>
#include <fstream>
#include <iomanip>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#include <malloc.h>
namespace testba{
struct Sample{int systems,accepted,tests,refresh;double loss,wall,cpu;};
struct Stamp{timespec w,c;};
static inline Stamp now(){
    Stamp s;clock_gettime(CLOCK_MONOTONIC_RAW,&s.w);clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&s.c);return s;
}
double elapsed(timespec a,timespec b){return (b.tv_sec-a.tv_sec)+(b.tv_nsec-a.tv_nsec)*1.e-9;}
static Stamp tick;
static Sample samples[40];
static int head=0;
static inline void snapshot(int i,int accepted,int tests,int refresh,double loss){
    auto t=now();
    samples[head++]={i,accepted,tests,refresh,loss,elapsed(tick.w,t.w),elapsed(tick.c,t.c)};
}
}
#include "src/curvature.hpp"
using namespace testba;
using namespace std;
#ifdef LOCAL_POLISH
static const char* methodNames[]={"World","Relative","Frozen","Pullback","PullOnce","PullTwice","Chord","PointFinish"};
#else
static const char* methodNames[]={"World","Relative","Frozen","Pullback","PullOnce","PullTwice","Chord"};
#endif
void loadGraph(const char* path,Model& model,State& s){
    static_assert(sizeof(Vec)==24);
    ifstream f(path,ios::binary);f.exceptions(ios::failbit|ios::badbit);
    auto read=[&](void* p,size_t bytes){f.read(static_cast<char*>(p),bytes);};
    int32_t hdr[3]{};read(hdr,sizeof(hdr));
    model.n=hdr[0];int m=hdr[1];int nobs=hdr[2];
    if(model.n<2||model.n>100000||m<1||m>8000000||nobs<=m||nobs>30000000)throw runtime_error("input range");
    read(&model.B,sizeof(double));model.axis=2;
    s.c.resize(model.n);
    for(auto& a:s.c){for(auto& v:a.R)read(&v,24);read(&a.C,24);}
    vector<array<int32_t,2>> index(m);read(index.data(),8*size_t(m));
    s.P.resize(m);read(s.P.data(),24*size_t(m));model.t.resize(m);
    vector<Vec> y(nobs);read(y.data(),24*size_t(nobs));
    for(int j=0;j<m;++j){
        auto& t=model.t[j];
        int len=index[j][1];t.p=index[j][0];
        if(len<2||len>model.n||t.p<0||t.p>model.n-len||model.marks>nobs-len)
            throw runtime_error("invalid segment");
        t.k=t.p+len/2;t.b=len-1;model.span=max(model.span,len);t.m.resize(len);
        for(int i=0;i<len;++i)t.m[i]={t.p+i,y[model.marks++]};
    }
    if(model.marks!=nobs||!(model.B>0)||!s.local(model))throw runtime_error("invalid calibration or support");
    model.base=s.L[0];
}

struct ResultC:Times {
    double correct=0;
    int won=0,damped=0,fail=0,clamp=0;
};
struct Event {int i,rep;double value,wall,cpu;};
Event events[205];int nev=0;
static void mark(int i,int rep,double val){
    auto a=now();events[nev++]={i,rep,val,elapsed(tick.w,a.w),elapsed(tick.c,a.c)};
}
ResultC run(const Model& z,const State& init,int mode,State& result,bool full=false,int limit=40){
    auto start=Clock::now();ResultC t;head=nev=0;
    Border B(z,z.span,false,false);W8 w(z);State s=init,v=init,alt;
    vector<Vec> p(z.t.size());Corrector C;
    double mu=0;t.init=t.final=loss(z,s,false);t.pack=millis(start);
    while(t.systems<limit){
        ++t.systems;double old=t.final;auto b=Clock::now();t.damped+=(mu>0);
        bool ok=w.build<true>(z,s,B,mu);
        t.build+=millis(b);b=Clock::now();
        ok=ok&&B.factor(z,mu);
        t.linear+=millis(b);b=Clock::now();
        if(!ok)++t.fail;
        if(ok){
            w.points<true>(z,s,B,p,mu);
            for(int k=0;k<(full?1:9);k++){
                t.tests++;
                if(!update(z,s,B.g,p,mode?Shift:Search,std::ldexp(1.,-k),v))continue;
                double cost=loss(z,v,false);
                if(!(cost<old))continue;
                mark(t.systems,0,cost);
                // Preserve the original termination test. Skip corrections when it will fire.
                bool innerStop=false;
                int reps=mode==6?4:mode==5?2:1;
                if(mode>=2&&(!k)&&!mu&&(mode<=3||mode==6||t.systems==1)&&old-cost>1e-7*old){
                    auto q=Clock::now();
                    if(alt.c.empty())alt=s;
                    for(int rep=1;rep<=reps;rep++){
                        if(mode==2)C.run<false>(z,s,v,w,B,p,rep==1);
                        else C.run<true>(z,s,v,w,B,p,rep==1);
                        ++t.refresh;++t.tests;
                        double E=update(z,s,B.g,p,Shift,1.,alt)?loss(z,alt,false):inf;
                        mark(t.systems,rep,E);
                        if(!(E<cost))break;
                        innerStop=mode==6&&cost-E<=1e-7*cost;
                        ++t.won;std::swap(v,alt);cost=E;
                        if(innerStop)break;
                    }
#ifdef LOCAL_POLISH
                    if(mode==7){
                        // An exploratory local pass at the first corrected pose.
                        fill(B.g.begin(),B.g.end(),0.);
                        w.points<true>(z,v,B,p,0.);
                        alt.c=v.c;
                        for(size_t j=0;j<p.size();++j)alt.P[j]=v.P[j]+p[j];
                        double E=loss(z,alt,false);++t.tests;
                        mark(t.systems,-1,E);
                        if(E<cost){v.P.swap(alt.P);cost=E;}
                    }
#endif
                    t.correct+=millis(q);
                }
                std::swap(s,v);t.final=cost;t.accepted++;
                if(innerStop)t.k=1;
                if(mode&&!s.local(z))throw std::runtime_error("invalid range");
                break;
            }
        }
        t.move+=millis(b);
        snapshot(t.systems,t.accepted,t.tests,t.refresh,t.final);
        if(t.final<old){
            if(t.k||old-t.final<=1e-7*old)break;
            mu=mu<1.e-13?0:mu*.15;
        }else{
            if(full)break;
            mu=mu==0?1.e-9:10*mu;
            if(mu>1e4)break;
        }
    }
    t.ms=millis(start);result=std::move(s);return t;
}
void subset(int n,Model& z,State& s){
    if(n==z.n)return;
    if(n<3||n>z.n)throw runtime_error("prefix length");
    z.n=n;z.marks=0;z.span=0;s.c.resize(n);
    int k=0;
    for(int j=0;j<int(z.t.size());j++){
        auto& a=z.t[j];
        if(a.p+a.b>=n)continue;
        z.marks+=a.b+1;z.span=max(z.span,a.b+1);
        if(k!=j){z.t[k]=std::move(a);s.P[k]=s.P[j];}k++;
    }
    z.t.resize(k);s.P.resize(k);
    if(k==0||!s.local(z))throw runtime_error("empty or invalid subset");
}
int once(const Model& z,const State& init,int mode,int position,double initial){
    State result;
    rusage before{},after{};
    getrusage(RUSAGE_SELF,&before);tick=now();
    auto r=run(z,init,mode,result);
    const auto end=now();
    getrusage(RUSAGE_SELF,&after);
    const double wall=elapsed(tick.w,end.w),cpu=elapsed(tick.c,end.c);
    const double cost=loss(z,result,false);
    if(!isfinite(cost)||abs(cost-r.final)>1.e-10||abs(r.init-initial)>1.e-10||head!=r.systems)
        throw runtime_error("independent objective or trace discrepancy");
    auto label=methodNames[mode];
    for(int i=0;i<nev;i++){
        const auto& a=events[i];
        cout<<"event "<<label<<" "<<a.i<<" "<<a.rep<<" "<<a.value<<" "<<a.wall<<" "<<a.cpu<<"\n";
    }
    for(int i=0;i<head;i++){
        const auto& a=samples[i];
        cout<<"step "<<label<<" "<<a.systems<<" "<<a.accepted<<" "<<a.tests<<" "<<a.refresh<<" "<<a.loss<<" "<<a.wall<<" "<<a.cpu<<"\n";
    }
    cout<<"end "<<label<<" "<<position<<" "<<r.init<<" "<<r.final<<" "<<wall<<" "<<cpu<<" "
        <<r.systems<<" "<<r.accepted<<" "<<r.tests<<" "<<r.refresh<<" "<<r.pack*.001<<" "<<r.build*.001<<" "<<r.linear*.001<<" "
        <<r.move*.001<<" "<<r.correct*.001<<" "<<r.won<<" "<<r.damped<<" "<<r.fail<<" "<<r.k<<" "
        <<after.ru_maxrss<<" "<<after.ru_majflt-before.ru_majflt<<" "<<after.ru_nivcsw-before.ru_nivcsw<<" "<<after.ru_minflt-before.ru_minflt<<endl;
    return 0;
}
#ifndef DIAGNOSTIC
int main(int argc,char**argv)try{
    if(argc!=2&&argc!=3)return 2;
    Model z;State s;loadGraph(argv[1],z,s);
    if(argc==3)subset(stoi(argv[2]),z,s);
    const double initial=loss(z,s,false);
    if(!isfinite(initial))throw runtime_error("nonfinite start");
#ifdef LOCAL_POLISH
    vector<int> order{7};
#else
    vector<int> order{0,1,2,3,4,5,6};
#endif
    mt19937 rng(20261224);shuffle(order.begin(),order.end(),rng);
    cout<<setprecision(17)<<"graph "<<z.n<<" "<<z.t.size()<<" "<<z.marks<<" "<<z.span<<" "<<initial<<endl;
    malloc_trim(0);
    int errors=0;
    for(int index=0;index<int(order.size());index++){
        int mode=order[index];cout<<"start "<<index+1<<" "<<methodNames[mode]<<endl;
        pid_t child=fork();if(child<0)throw runtime_error("fork");
        if(!child){
            try{int ret=once(z,s,mode,index+1,initial);_exit(ret);}
            catch(const exception& e){cerr<<methodNames[mode]<<" "<<e.what()<<endl;_exit(1);}
        }
        int status=0;
        if(waitpid(child,&status,0)!=child)throw runtime_error("waitpid");
        if(!WIFEXITED(status)||WEXITSTATUS(status)!=0){cout<<"failed "<<methodNames[mode]<<" "<<status<<endl;errors++;}
    }
    return errors?1:0;
}catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
#endif
