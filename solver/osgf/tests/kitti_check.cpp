// Synthetic differential and algebra checks for the integrated stereo solver.
#include <random>
#include "../control.hpp"
#include "../kitti/graph.hpp"
#include "../kitti/stream.hpp"
using ArrayD=Eigen::VectorXd;
using Dense=Eigen::MatrixXd;


static Vec prediction(const State& x,int frame,size_t j,double B){
    auto& c=x.c[frame];
    Vec p=applyR(c.R,x.P[j]-c.C);
    if(!(p.z>0))throw runtime_error("depth");
    return {p.x/p.z,p.y/p.z,(p.x-B)/p.z};
}
static void setup(Model& z,State& s){
    z.n=51;z.B=.212;z.span=11;z.base=1.;
    Rot I{Vec{1,0,0},Vec{0,1,0},Vec{0,0,1}};
    for(int f=0;f<z.n;++f){
        Rot R=rotate(I,{.005*sin(.6*f),.006*f,.01*cos(.4*f)});
        s.c.push_back({R,{.081*f,.021*sin(.1*f),.019*f}});
    }
    mt19937_64 gen(2731);uniform_real_distribution<double> q(-1,1);
    for(int i=0;i<=z.n-z.span;++i)for(int l=0;l<17;l++){
        Track t;t.p=i;t.b=z.span-1;t.k=i+z.span/2;
        size_t j=s.P.size();
        s.P.push_back(s.c[t.k].C+Vec{q(gen)*1.1,q(gen)*.9,4.+q(gen)*1.6});
        for(int f=i;f<=i+t.b;f++){
            Vec v=prediction(s,f,j,z.B)+.00012*Vec{q(gen),q(gen),q(gen)};
            t.m.push_back({f,v});++z.marks;
        }
        z.t.push_back(t);
    }
    if(!s.local(z))throw runtime_error("chart");
}
// Compare the adapter's action and Gram against an explicit W W^T.
// A masked problem must have zero exterior rows and columns and be SPD
// on the retained coordinates. Add identity on the null complement for LLT.
static void testWindows(EigenSchur& H,int dim,const vector<int>* mask=nullptr){
    Dense W=Dense::Zero(dim,dim);
    for(const auto& w:H.windows){
        int n=w.last-w.at,q=w.last-w.first;
        Dense core=Dense::Identity(n,n).rightCols(q);
        w.l.transpose().triangularView<Eigen::Upper>().solveInPlace(core);
        W.block(w.at,w.first,n,q)=core;
    }
    if(mask)for(int j=0;j<dim/6;j++)if(!(*mask)[j]){
        W.middleRows(6*j,6).setZero();
        W.middleCols(6*j,6).setZero();
    }
    Dense M(dim,dim);ArrayD e=ArrayD::Zero(dim),r(dim);
    for(int i=0;i<dim;i++){
        e(i)=1;H.applyWindows(e,r,mask);M.col(i)=r;e(i)=0;
    }
    double err=(M-M.transpose()).norm()/M.norm();
    double delta=(M-W*W.transpose()).norm()/M.norm();
    ArrayD q=ArrayD::LinSpaced(dim,-1.,1.);
    double gram=std::abs(H.whitenWindows(q,mask).squaredNorm()/q.dot(M*q)-1.);
    if(mask)for(int j=0;j<dim/6;j++)if(!(*mask)[j]){
        if(!M.middleRows(6*j,6).isZero(0.) || !M.middleCols(6*j,6).isZero(0.))
            throw runtime_error("masked exterior");
        M.block<6,6>(6*j,6*j).setIdentity();
    }
    Eigen::LLT<Dense> L(.5*(M+M.transpose()));
    if(!(err<1e-11 && delta<1e-11 && gram<1e-11)||L.info()!=Eigen::Success)
        throw runtime_error("window reference, symmetry or positivity");
    cout<<"window_matrix "<<dim<<" "<<bool(mask)<<" "<<err<<" "<<delta<<" "<<gram<<" "
        <<L.matrixLLT().diagonal().minCoeff()<<"\n";
}

// Separate reference decoder for the differential check. It transports
// camera increments first and updates point coordinates in a second pass.
static bool updateReference(const Model& z,const State& s,const V& g,
                            const vector<Vec>& p,State& v){
    auto rot=[&](int i){return at(g.data()+6*i);};
    auto tr=[&](int i){return at(g.data()+6*i+3);};
    for(int i=0;i<z.n-1;i++){
        const auto& b=s.e[i];auto& a=v.e[i];
        a.A=rotate(b.A,rot(i+1)-applyR(b.A,rot(i)));
        a.d=b.d+(cross(rot(i),b.d)+applyR(s.c[i].R,tr(i+1)-tr(i)));
        a.s=1.;
    }
    for(size_t j=0;j<p.size();j++){
        int k=z.t[j].k;const auto& c=s.c[k];
        Vec q=applyR(c.R,s.P[j]-c.C),dq=cross(rot(k),q)+applyR(c.R,p[j]-tr(k));
        double iz=1/q.z;
        Vec du=iz*Vec{dq.x-q.x*iz*dq.z,dq.y-q.y*iz*dq.z,0.};
        du.z=s.u[j].z*(0.-iz*dq.z);
        v.u[j]=s.u[j]+du;
        v.u[j].z=max(v.u[j].z,1.e-6);
    }
    return v.global(z);
}
int main()try{
    cout<<setprecision(16);
    Model z;State s;setup(z,s);State v=s;
    EigenSchur H(z);
    H.width=8;H.halo=4;
    if(!H.edgeBuild(z,s)||!H.iterative(z,s))throw runtime_error("initial solve");
    testWindows(H,6*(z.n-1));

    // Take a genuine partial step so both progress and correction are present.
    for(auto& a:H.g)a*=.63;
    for(auto& a:H.rhsP)a*=.63;
    V g0=H.g;vector<Vec> p0(s.P.size()),p1(s.P.size());
    H.points(z,p0);
    double val=streamTrial(z,s,H,1.,v);
    if(!(val<loss(z,s)))throw runtime_error("predictor");
    Corrector corr;corr.run(z,s,v,H);
    testWindows(H,6*(z.n-1));
    auto phase=H.phase;
    if(!(phase.tau>0 && phase.tau<1 && phase.shift< -1e-8 && H.slope>0 && !H.fallback))throw runtime_error("phase");
    cout<<"phase "<<phase.tau<<" "<<phase.drift<<" "<<phase.shift<<"\n";
    // The streaming trial applies the private mixed RHS once.
    State out=s;
    double mixed=streamTrial(z,s,H,1.,out);
    H.points(z,p1);
    auto atStep=[&](double t){
        State x=s;
        V g=g0;vector<Vec> p=p0;
        for(size_t j=0;j<g.size();j++)g[j]+=t*(H.g[j]-g0[j]);
        for(size_t j=0;j<p.size();j++)p[j]=p[j]+t*(p1[j]-p0[j]);
        if(!updateReference(z,s,g,p,x))throw runtime_error("trial transport");
        double fa=0.,fb=0.;
        for(size_t j=0;j<z.t.size();j++)for(const auto& ob:z.t[j].m){
            Vec r=prediction(x,ob.frame,j,z.B)-ob.meas;
            Vec r0=prediction(s,ob.frame,j,z.B)-ob.meas;
            fa+=.5*dot(r,r);fb+=dot(r,r0);
        }
        return pair{fa,fb};
    };
    double mismatch=abs(2*atStep(1).first-mixed)/mixed;
    if(!(mismatch<1e-10 && mixed<val))throw runtime_error("streaming trial");
    cout<<"stream_error "<<mismatch<<"\n";
    // Mixed solve gives curvature = (a+shift*b)^T d. The identity uses
    // the Galerkin property of the finite-iteration PCG step.
    double end=H.slope,vel=(H.slope-H.predicted)/phase.shift;
    double step=.001;
    auto [al,bl]=atStep(-step);auto [ar,br]=atStep(step);
    double fdEnd=(al-ar)/(.002),fdVel=(bl-br)/(.002);
    double errA=abs(fdEnd-end)/abs(end),errB=abs(fdVel-vel)/abs(vel);
    cout<<"derivative_endpoint "<<end<<" "<<fdEnd<<" "<<errA<<"\n";
    cout<<"derivative_velocity "<<vel<<" "<<fdVel<<" "<<errB<<"\n";
    if(!(errA<1e-6 && errB<1e-6))throw runtime_error("pullback");
    vector<int> active(z.n-1);
    for(int j=0;j<z.n-1;j++)active[j]=(j<8 || j>=16) && j%5!=0;
    EigenSchur patch(z);
    if(!patch.edgeBuild(z,s)||!patch.iterative(z,s,&active))throw runtime_error("patch");
    testWindows(patch,6*(z.n-1),&active);
    cout<<"PASS\n";
}catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
