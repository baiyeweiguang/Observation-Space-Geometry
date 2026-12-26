// Small deterministic checks for the inverse-depth pullback and state update.
// No baseline or dataset is needed.
#include "../bal/bal.hpp"
#include "../bal/point_feedback.hpp"
static V3 phi(const V3& q){return V3(q.x(),q.y(),1.)/q.z();}
static double checkTransport(){
  const M3 R0=cay(V3(.21,-.27,.09)),R1=cay(V3(-.1,.2,-.15));
  const V3 g(-.85,.42,.7);
  M3 G;G<<3.,-.3,.2,-.3,2.,-.1,.2,-.1,1.;
  double worst=0;
  for(int run=0;run<6;run++){
    V3 u(.2*run,.1-.3*run,(run%2?-1.:1.)*(3.+run));
    V3 w(1.-.1*run,.9-.04*run,(run%2?-1.:1.)*(2.+.6*run));
    auto shifted=[&](const V3& v)->V3{
       return R1.transpose()*phi(phi(w)+phi(u+R0*v)-phi(u));
    };
    M3 T;
    for(int i=0;i<3;i++){
       V3 h=V3::Unit(i)*1e-5;
       T.col(i)=(shifted(h)-shifted(-h))/(2e-5);
    }
    V3 want=T*G*T.transpose()*g;
    V3 got=feedback::transported(G,R0,R1,u,w,g);
    worst=max(worst,(want-got).norm()/want.norm());
    Camera a{R1,V3(.3,.4,.2),V3(640,0,0)};
    V3 p=a.C+R1.transpose()*w,d=.07*got;
    V3 q=feedback::lift(p,a,d);
    const V3 m=R1*d;
    V3 exact=phi(w)+(V3(m.x(),m.y(),0)-phi(w)*m.z())/w.z();
    if((phi(R1*(q-a.C))-exact).norm()>5e-13)throw runtime_error("lift");
  }
  if(!(worst<1e-8))throw runtime_error("tangent transport");
  return worst;
}
int main()try{
  omp_set_dynamic(0);omp_set_num_threads(3);
  double err=checkTransport();
  Graph g;State s,v;g.n=5;g.k=24;g.root=1;
  for(int i=0;i<g.n;i++){
    Camera c{cay(V3(0,.02*i,.005*i)),V3(.35*i,.08*i,0),V3(620,-.02,.002)};
    s.c.push_back(c);v.c.push_back(c);
    if(i!=g.root)v.c.back().C+=V3(.009*i,.006*i,-.003*i);
  }
  g.off.push_back(0);
  for(int j=0;j<g.k;j++){
    V3 p(.05*j+.16*sin(.7*j),.5*cos(.4*j),-3.2-.04*j);
    s.p.push_back(p);v.p.push_back(p+V3(.18,.05,.05*j));
    for(int l=0;l<2+j%4;l++){
      int i=(j+3*l)%g.n;auto& c=s.c[i];
      g.a.push_back(i);g.y.push_back(project(c.R*(p-c.C),c.f));
    }
    g.off.push_back(g.a.size());
  }
  g.m=g.a.size();g.index();Linear L(g);
  if(!L.build(s,.001,true))throw runtime_error("assembly");
  State before=v;
  double old=loss(g,before);feedback::Stats st;
  double newer=feedback::score(g,s,v,L,st);
  double mismatch=abs(newer-loss(g,v))/(1.+newer);
  if(!(newer<old && mismatch<1e-12 && st.active==g.k && st.pulled>0 && st.pulled<=g.k && abs(old-newer-st.frozenGain)<1e-9*old)){
     cerr<<"before "<<old<<" after "<<newer<<" mismatch "<<mismatch<<" pulled "<<st.pulled<<endl;
     throw runtime_error("cost");
  }
  for(int i=0;i<g.n;i++){
     if((v.c[i].C-before.c[i].C).norm() || (v.c[i].R-before.c[i].R).norm()
         || (v.c[i].f-before.c[i].f).norm())throw runtime_error("camera changed");
  }
  for(int j=0;j<g.k;j++)if(feedback::error(g,v,j,v.p[j])>feedback::error(g,before,j,before.p[j]))
     throw runtime_error("increasing local error");
  cout<<setprecision(12)<<"tangent_error "<<err<<" active "<<st.active<<" pulled "<<st.pulled
      <<" loss_before "<<old<<" loss_after "<<newer
      <<" recomputed_error "<<mismatch<<endl;
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}

