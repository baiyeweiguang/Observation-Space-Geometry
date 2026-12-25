#define DIAGNOSTIC
#define LOCAL_POLISH
#include "single.cpp"
#include <numeric>
#include "stress.hpp"
// Iterate only on incident tracks. Every disconnected exterior motion is rigid.
int main(int argc,char**argv)try{

 if(argc<2)throw runtime_error("motion graph.bin [width eps mode halo sweeps level seed]");
 int width=argc>2?stoi(argv[2]):16;
 const double eps=argc>3?stod(argv[3]):1e-6;
 if(width<2||width>64||!(eps>0))throw runtime_error("settings");
 double budget=1e-7,tol=.02;
 int radius=1,cap=40;
 Model z;State s;loadGraph(argv[1],z,s);
 string mode=argc>4?argv[4]:"Local";
 bool local=mode!="Zero";
 int halo=argc>5?stoi(argv[5]):10, sweeps=argc>6?stoi(argv[6]):2;
 if(halo<0||halo>64||sweeps<1||sweeps>10||width+2*halo>=z.n-1)throw runtime_error("invalid window");
 if(mode!="World"&&mode!="Local"&&mode!="Depth"&&mode!="Rigid"&&mode!="Stress"&&mode!="Zero"&&mode!="Chord")throw runtime_error("mode");
 auto setup=[&](EigenSchur& H){H.local=local;H.width=width;H.halo=halo;H.sweeps=sweeps;};
 perturb(z,s,argc>7?stod(argv[7]):0,argc>8?stoi(argv[8]):73);
 double initial=loss(z,s,false);
 if(!isfinite(initial))throw runtime_error("infeasible initial state");cout<<setprecision(17)<<"initial "<<initial<<"\n"; malloc_trim(0);tick=now();
 if(mode=="World")return once(z,s,0,1,initial);
 State a=s,b=s;
 long long visits=0,blocks=0,npcg=0;
 cout<<setprecision(17);
 bool direct=false;
 double cost=initial;bool rescue=true;
 auto stamp=[&](int step, int pcg){
   auto t=now();
   cout<<"checkpoint "<<step<<" "<<cost<<" "<<pcg<<" "<<elapsed(tick.w,t.w)<<" "<<elapsed(tick.c,t.c)<<"\n";
 };

 // Conditional model constants. These values are hypotheses, not measurements.
 const double eta=.35,lambda=.10;
 int pulls=0,full=0,accepted=0;
 string reason="repair_cap";
 {
 EigenSchur H(z,true);setup(H);
 vector<Vec> p(z.t.size());Corrector corr;
 if(!H.edgeBuild(z,s))throw runtime_error("edge assembly");
 double assembled=elapsed(tick.w,now().w);
 if(!H.iterative(z,s,.01))throw runtime_error("initial PCG");
 H.points(z,p);
 visits+=z.marks;blocks+=z.n-1;full++;
 for(int back=0;back<12;back++){
    if(update(z,s,H.g,p,Shift,ldexp(1.,-back),a)){
      double val=loss(z,a,false);
      if(val<cost){cost=val;rescue=back>0;break;}
    }
 }
 if(!(cost<initial))throw runtime_error("no descent");
 stamp(++accepted,H.niter);
 cout<<"assembly "<<assembled<<" "<<H.windows.size()<<" "<<H.niter<<"\n";
 for(int i=0;!rescue && i<4;i++){
   corr.ctol=i==0?.04:.08;
   if(!i && (mode=="Stress"||mode=="Rigid"||mode=="Depth"))
     stressStep(z,s,a,H,p,corr,mode!="Depth",mode!="Rigid");
   else if(!i && mode=="Chord")corr.run<false>(z,s,a,H,p);
   else corr.run<true>(z,s,a,H,p);
   ++pulls;
   double val=update(z,s,H.g,p,Shift,1.,b)?loss(z,b,false):inf;
   double drop=cost-val,m=corr.dp+H.decrement;
   double e=sqrt(max(0.,H.tail)/lambda);
   double post=pow(eta*sqrt(max(0.,m))+e,2)/(1.-eta);
   double prior=(m+e*e)/(1.-eta)-drop;
   double bound=min(prior,post);
   cout<<"pull "<<pulls<<" "<<H.niter<<" "<<val<<" "<<drop<<" "<<m<<" "<<H.tail<<" "<<bound<<" "<<drop/m<<"\n";
   if(!(drop>0.)){rescue=true;break;}
   swap(a,b);cost=val;stamp(++accepted,H.niter);
   if((i>0||mode=="Zero") && !(m>0 && abs(drop/m-1.)<=eta && bound>=0.)){rescue=true;break;}
   if((i>0||mode=="Zero") && bound<=eps*cost){reason="model";break;}
   if(i==3)rescue=true;
 }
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
    for(int j=0;j<int(z.t.size());j++){
        auto& t=z.t[j];
        if(sum[t.p+t.b]==sum[t.p])continue;
        m.t.push_back(t);m.marks+=t.m.size();ids.push_back(j);u.P.push_back(a.P[j]);
    }
    if(!u.local(m))throw runtime_error("patch");
    State v=u;
    EigenSchur B(m,true);if(local)setup(B);
    if(!B.edgeBuild(m,u)||!B.iterative(m,u,tol,&active))throw runtime_error("pcg");
    vector<Vec> d(ids.size());B.points(m,d);
    double old=loss(m,u,false),drop=0;
    int k=0;
    for(;k<12;k++){
        if(!update(m,u,B.g,d,Shift,ldexp(1.,-k),v))continue;
        drop=old-loss(m,v,false);
        if(drop>0.)break;
    }
    if(k==12){reason="backtrack";break;}
    // Restore the exact complement through the common relative decoder.
    a.e=v.e;
    for(int j=0;j<int(ids.size());j++)a.u[ids[j]]=v.u[j];
    if(!a.global(z))throw runtime_error("merge");
    cost-=drop;
    visits+=m.marks;blocks+=count;npcg+=B.niter;
    stamp(++accepted,npcg);
    cout<<"patch "<<it+1<<" "<<count<<" "<<m.marks<<" "<<B.niter<<" "<<k<<" "<<cost<<" "<<drop<<"\n";
    if(drop<=min(1e-8,.01*eps)*cost){reason="small";break;}
    vector<int> next(z.n-1);
    for(int j=0;j<z.n-1;j++)if(active[j] && B.leverage[j]>=budget*cost/(z.n-1))
      for(int r=max(0,j-radius);r<=min(z.n-2,j+radius);r++)next[r]=1;
    active=move(next);
  }
 }

 cout<<"work "<<EigenSchur::rounds<<" "<<EigenSchur::tiles<<" "<<EigenSchur::largest<<endl;
 cout<<"status "<<reason<<" "<<pulls<<" "<<full<<" "<<rescue<<" "<<width<<"\n";
 double check=loss(z,a,false);auto end=now();
 if(abs(cost-check)>1e-9||!isfinite(check)||EigenSchur::numericFactors!=int(direct))throw runtime_error("check");
 cout<<"final "<<check<<" "<<visits<<" "<<blocks<<" "<<npcg<<" "<<EigenSchur::numericFactors<<" "<<EigenSchur::globalSolves<<" "<<elapsed(tick.w,end.w)<<" "<<cost-check<<" "<<elapsed(tick.c,end.c)<<endl;
}catch(const exception& e){cerr<<e.what()<<endl;return 1;}
