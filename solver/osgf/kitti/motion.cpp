#include "../solution.hpp"
#include "../control.hpp"
#include "graph.hpp"
#include "stream.hpp"

int main(int argc,char**argv)try{
 if(argc<2 || argc>4)throw runtime_error("motion graph.bin [width=8 eps=1e-6]");
 int width=argc>2?stoi(argv[2]):8;
 const double eps=argc>3?stod(argv[3]):1e-6;
 if(width<2||width>64||!(eps>0))throw runtime_error("settings");
 double budget=1e-7;
 int radius=1,cap=40;
 Model z;State s;loadGraph(argv[1],z,s);
 double initial=loss(z,s);
 if(!isfinite(initial))throw runtime_error("infeasible initial state");cout<<setprecision(17)<<"initial "<<initial<<"\n"; malloc_trim(0);tick=now();

 // streamTrial writes each state in full before its first use.
 auto blank=[&](){
    State v;
    v.c.resize(s.c.size());v.e.resize(s.e.size());v.L.resize(s.L.size());
    v.P.resize(s.P.size());v.u.resize(s.u.size());
    return v;
 };
 State a=blank(),b=blank();
 long long visits=0,blocks=0,npcg=0;
 cout<<setprecision(17);
 const double goal=osg::targetSSE();
 double cost=initial;bool rescue=true;
 auto stamp=[&](int step, int pcg){
   auto t=now();
   cout<<"checkpoint "<<step<<" "<<cost<<" "<<pcg<<" "<<elapsed(tick.w,t.w)<<" "<<elapsed(tick.c,t.c)<<"\n";
 };

 // Coefficients of the model-based stopping estimate.
 const double eta=.35,lambda=.10;
 int pulls=0,full=0,accepted=0;
 string reason="repair_cap";
 auto done=[&](){
    if(goal<0 || !(cost<=goal))return false;
    // For a local patch the accumulated cost can differ from the full
    // objective by roundoff. Check marginal decisions before stopping.
    if(cost>goal-1e-9 && loss(z,a)>goal)return false;
    reason="target";
    return true;
 };
 if(initial<=goal){a=s;rescue=false;reason="target";}
 else {
 EigenSchur H(z);
 H.width=width;H.halo=min(4,width);
 Corrector corr;
 auto trace=[&](int i,double wall){
   auto u=H.phase;
   cout<<"phase "<<i<<" "<<u.tau<<" "<<u.alpha<<" "<<u.shift<<" "<<u.drift<<" "
       <<"0 0 0 0 "
       <<H.slope<<" "<<H.predicted<<" "<<H.tail<<" "<<H.pcgTol<<" "<<wall
       <<" "<<"0 "<<H.fallback<<" "<<H.aa<<" "<<H.ab<<" "<<H.bb<<" "<<H.gain<<" "<<H.last<<" "<<H.tail<<"\n";
 };
 if(!H.edgeBuild(z,s))throw runtime_error("edge assembly");
 double assembled=elapsed(tick.w,now().w);
 if(!H.iterative(z,s))throw runtime_error("initial PCG");
 visits+=z.marks;blocks+=z.n-1;full++;
 for(int back=0;back<12;back++){
    double h=ldexp(1.,-back);
    double val=streamTrial(z,s,H,h,a);
    double pred=h*(2*H.slope-h*(2*H.slope-H.predicted));
    if(osg::accept(cost-val,pred)){
      rescue=osg::refresh(cost-val,pred);cost=val;
      if(back){
        for(double& x:H.g)x*=h;
        for(auto& y:H.rhsP)y*=h;
      }
      break;
    }
 }
 if(!(cost<initial))throw runtime_error("no descent");
 stamp(++accepted,H.niter);trace(0,elapsed(tick.w,now().w));
 cout<<"assembly "<<assembled<<" "<<H.windows.size()<<" "<<H.niter<<"\n";
 if(done())rescue=false;
 for(int i=0;!rescue && i<4 && reason!="target";i++){
   auto t=now();
   corr.run(z,s,a,H);
   ++pulls;
   double val=streamTrial(z,s,H,1.,b);
   trace(pulls,elapsed(t.w,now().w));
   double drop=cost-val,m=H.predicted;
   double e=sqrt(max(0.,H.tail)/lambda)+abs(H.phase.shift)*sqrt(H.bb);
   double post=pow(eta*sqrt(max(0.,m))+e,2)/(1.-eta);
   double prior=(m+e*e)/(1.-eta)-drop;
   double bound=min(prior,post);
   cout<<"pull "<<pulls<<" "<<H.niter<<" "<<val<<" "<<drop<<" "<<m<<" "<<H.tail<<" "<<bound<<" "<<drop/m<<"\n";
   if(!osg::accept(drop,m)){rescue=true;break;}
   H.cap=H.phase.tau;swap(a,b);cost=val;stamp(++accepted,H.niter);
   if(done())break;
   if(osg::refresh(drop,m)){rescue=true;break;}
   if(bound>=0. && bound<=eps*cost){reason="model";break;}
   if(i==3)rescue=true;
 }
 cout<<"solve 0 0 "<<H.windowSetup<<" "<<H.iterTime<<" "<<H.niter<<"\n";
 npcg=H.niter;
 }
 if(rescue){
  vector<int> active(z.n-1,1);
  Model m;m.B=z.B;m.n=z.n;m.base=1;m.span=z.span;
  vector<int> ids;
  for(int it=0;it<cap;it++){
    int count=accumulate(active.begin(),active.end(),0);
    if(!count){reason="empty";break;}
    vector<int> sum(z.n);
    partial_sum(active.begin(),active.end(),sum.begin()+1);
    State u;u.c=a.c;
    m.t.clear();ids.clear();m.marks=0;
    // The patch uses a temporary view of the selected contiguous tracks.
    // Transfer their buffers back before evaluating any global operation.
    if(it==0){m.t.reserve(z.t.size());ids.reserve(z.t.size());}
    u.P.reserve(z.t.size());
    for(int j=0;j<int(z.t.size());j++){
        auto& t=z.t[j];
        if(sum[t.p+t.b]==sum[t.p])continue;
        m.marks+=t.m.size();m.t.push_back(std::move(t));ids.push_back(j);u.P.push_back(a.P[j]);
    }
    if(!u.local(m))throw runtime_error("patch");
    State v=u;
    EigenSchur B(m);B.width=width;B.halo=min(4,width);
    if(!B.edgeBuild(m,u)||!B.iterative(m,u,&active))throw runtime_error("pcg");
    double old=loss(m,u),drop=0;
    int k=0;
    for(;k<12;k++){
        double h=ldexp(1.,-k);
        drop=old-streamTrial(m,u,B,h,v);
        double pred=h*(2*B.slope-h*(2*B.slope-B.predicted));
        if(osg::accept(drop,pred))break;
    }
    for(size_t j=0;j<ids.size();j++)z.t[ids[j]]=std::move(m.t[j]);
    if(k==12){reason="backtrack";break;}
    // Restore the exact complement through the common relative decoder.
    a.e=v.e;
    for(int j=0;j<int(ids.size());j++)a.u[ids[j]]=v.u[j];
    if(!a.global(z))throw runtime_error("merge");
    cost-=drop;
    visits+=m.marks;blocks+=count;npcg+=B.niter;
    stamp(++accepted,npcg);
    cout<<"patch "<<it+1<<" "<<count<<" "<<m.marks<<" "<<B.niter<<" "<<k<<" "<<cost<<" "<<drop<<"\n";
    if(done())break;
    if(drop<=min(1e-8,.01*eps)*cost){reason="small";break;}
    vector<int> next(z.n-1);
    for(int j=0;j<z.n-1;j++)if(active[j] && B.leverage[j]>=budget*cost/(z.n-1))
      for(int r=max(0,j-radius);r<=min(z.n-2,j+radius);r++)next[r]=1;
    active=move(next);
  }
 }

 cout<<"work "<<0<<" "<<EigenSchur::tiles<<" "<<EigenSchur::largest<<endl;
 cout<<"status "<<reason<<" "<<pulls<<" "<<full<<" "<<rescue<<" "<<width<<"\n";
 double check=loss(z,a);auto end=now();
 if(abs(cost-check)>1e-9||!isfinite(check))throw runtime_error("check");
 osg::saveSolution(1,z.n,z.t.size(),z.B,check,[&](int i){
    const auto& c=a.c[i];auto& r=c.R;
    return std::array<double,15>{r[0].x,r[0].y,r[0].z,r[1].x,r[1].y,r[1].z,
               r[2].x,r[2].y,r[2].z,c.C.x,c.C.y,c.C.z,1.,0.,0.};
 },[&](int j){
    const auto& p=a.P[j];return std::array<double,3>{p.x,p.y,p.z};
 });
 cout<<"final "<<check<<" "<<visits<<" "<<blocks<<" "<<npcg<<" "<<0<<" "<<0<<" "<<elapsed(tick.w,end.w)<<" "<<cost-check<<" "<<elapsed(tick.c,end.c)<<endl;
 return osg::finishTarget(goal,check);
}catch(const exception& e){cerr<<e.what()<<endl;return 1;}
