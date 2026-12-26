// Independent small dense normal-equation check of the sparse BAL assembly,
// velocity forcing, private-coordinate metric, point recovery and SSE model.
// The test uses fixed synthetic tracks, no baseline or nonlinear optimization.
#include "../bal/bal.hpp"
int main()try{
  omp_set_dynamic(0);omp_set_num_threads(4);
  Graph g;State anchor,current;
  g.n=7;g.k=43;g.root=3;
  for(int i=0;i<g.n;i++){
     Camera c{cay(V3(.01*i,.03*i,-.002*i)),V3(.25*i,.03*i,.01*i),V3(670+3*i,-.03,.002)};
     anchor.c.push_back(c);current.c.push_back(c);
     if(i!=g.root)current.c.back().C+=V3(.002*i,-.005,.001);
     current.c.back().f[0]+=.4*i;
  }
  g.off.push_back(0);
  for(int j=0;j<g.k;j++){
     V3 p(.51+sin(.42*j),.6*cos(.66*j),-4.-.03*j);
     V3 d(.12*sin(.17*j),-.13*cos(.22*j),.1);
     anchor.p.push_back(p);current.p.push_back(p+.3*d);
     for(int k=0;k<2+j%6;k++){
        int i=(3*k+j)%g.n;g.a.push_back(i);
        const auto& c=anchor.c[i];
        g.y.push_back(project(c.R*(p+d-c.C),c.f));
     }
     g.off.push_back(g.a.size());
  }
  g.m=g.a.size();g.index();Linear L(g);
  double mu=.003;
  if(!L.build(anchor,mu,true)||!L.build(current,mu,false))throw runtime_error("assembly");
  const int n=9*g.n,k=3*g.k,m=2*g.m;
  MatrixXd J=MatrixXd::Zero(m,n+k);V residual(m),velocity(m);
  for(int j=0;j<g.k;j++)for(int h=g.off[j];h<g.off[j+1];h++){
     int i=g.a[h];auto& c=anchor.c[i];Row row(current.c[i],current.p[j],g.y[h]);
     J.block<2,9>(2*h,9*i)=row.A;J.block<2,3>(2*h,n+3*j)=row.B;
     residual.segment<2>(2*h)=row.residual;
     velocity.segment<2>(2*h)=g.y[h]-project(c.R*(anchor.p[j]-c.C),c.f);
  }
  J.middleCols(9*g.root,6).setZero();
  MatrixXd H=J.transpose()*J;
  H.diagonal()*=1.+mu;
  H.block<6,6>(g.root*9,g.root*9).setIdentity();
  V a=-J.transpose()*residual,b=J.transpose()*velocity;
  MatrixXd B=H.topRightCorner(n,k);
  MatrixXd Gi=H.bottomRightCorner(k,k).llt().solve(MatrixXd::Identity(k,k));
  MatrixXd S=H.topLeftCorner(n,n)-B*Gi*B.transpose();
  MatrixXd sparse=MatrixXd::Zero(n,n);
  for(size_t id=0;id<L.H.size();id++){
     auto [i,j]=g.pairlist[id];
     sparse.block<9,9>(9*i,9*j)=L.H[id];
     sparse.block<9,9>(9*j,9*i)=L.H[id].transpose();
  }
  V ha=a.head(n)-B*(Gi*a.tail(k)),hb=b.head(n)-B*(Gi*b.tail(k));
  MatrixXd D=MatrixXd::Zero(n,n);
  vector<M9> W(g.n);
  V white(n);
  for(int i=0;i<g.n;i++){
     auto block=S.block<9,9>(9*i,9*i);
     D.block<9,9>(9*i,9*i)=block;
     W[i]=block.llt().matrixU().solve(M9::Identity());
     white.segment<9>(9*i)=W[i].transpose()*L.endpoint.segment<9>(9*i);
  }
  L.blend(W,white,1.);
  V Da=D.llt().solve(ha),Db=D.llt().solve(hb);
  auto phase=osg::phase(ha.dot(Da)+a.tail(k).dot(Gi*a.tail(k)),
                        hb.dot(Da)+a.tail(k).dot(Gi*b.tail(k)),
                        hb.dot(Db)+b.tail(k).dot(Gi*b.tail(k)),1.);
  if(abs(phase.shift)<1e-4)throw runtime_error("feedback inactive");
  V d=H.llt().solve(a+phase.shift*b);
  V c=sparse.llt().solve(L.rhs),step(n+k);step.head(n)=c;
  vector<V3> p;L.recover(c,p);for(int j=0;j<g.k;j++)step.segment<3>(n+3*j)=p[j];
  double slope=a.dot(d),pred=residual.squaredNorm()-(residual+J*d).squaredNorm();
  const pair<const char*,double> errors[]={
     {"schur",(S-sparse).norm()/S.norm()},
     {"endpoint",(ha-L.endpoint).norm()/ha.norm()},
     {"velocity",(hb-L.force).norm()/hb.norm()},
     {"phase",abs(phase.shift-L.phase.shift)},
     {"direction",(d-step).norm()/d.norm()},
     {"slope",abs(slope-L.slope(c))/abs(slope)},
     {"predicted",abs(pred-L.predicted(c,p,mu))/abs(pred)}
  };
  cout<<setprecision(12)<<"shift "<<phase.shift;
  for(auto [label,value]:errors){
    cout<<" "<<label<<" "<<value;
    if(!isfinite(value)||value>1e-8)throw runtime_error(label);
  }
  cout<<endl;
}catch(exception&e){cerr<<e.what()<<endl;return 1;}
