#include "../solution.hpp"
#include "bal.hpp"
#include "basis.hpp"
#include "parallel.hpp"
#include "point_feedback.hpp"

// The preconditioner is built once per linearization and never sees the RHS.
static Level harmonic(const LocalOps& op,const State& s,int width){
    vector<Edge> edges;
    edges.reserve(op.S.size());
    for(size_t k=0;k<op.S.size();k++){
        auto [i,j]=op.g.pairlist[k];
        if(i!=j)edges.push_back({i,j,&op.S[k]});
    }
    vector<M9> fields(op.n);
    for(int i=0;i<op.n;i++){
        V3 u=s.c[i].C-s.c[op.g.root].C;
        M9 z=M9::Zero();
        z.topLeftCorner<6,6>().setIdentity();
        z.block<3,3>(3,0)=-hat(u);
        z.block<3,1>(3,6)=u;
        z(6,7)=s.c[i].f[0];z(7,8)=1;
        if(i==op.g.root)z.topRows<6>().setZero();
        fields[i]=op.W[i].triangularView<Upper>().solve(z);
    }
    return Level(op.n,edges,width,fields);
}

int main(int argc,char**argv)try{
    if(argc<3||argc>4)throw runtime_error("join graph.bin steps [width=8]");
    omp_set_dynamic(0);
    Graph g;State s,v,alt;g.load(argv[1],s);
    const int steps=stoi(argv[2]),width=argc>3?stoi(argv[3]):8;
    if(steps<1||width<2)throw runtime_error("invalid steps or width");
    double mu=.001;
    const double start=now(),goal=osg::targetSSE();
    g.index();Linear L(g);
    double energy=loss(g,s);
    vector<V3> points;
    Chart chart;
    cout<<setprecision(15)<<"start OSGF "<<g.n<<" "<<g.k<<" "<<g.m<<" "<<energy<<" "<<now()-start<<endl;
    bool preferWorld=false,reset=true;
    double cap=1.;
    for(int i=1;i<=steps && energy>goal;i++){
        const bool anchor=reset;
        double t=now();
        if(!L.build(s,mu,anchor))throw runtime_error("assembly");
        const double assembly=now()-t;
        t=now();
        LocalOps op(L);
        L.blend(op.W,op.rhs,cap);
        auto level=harmonic(op,s,width);
        const double setup=now()-t,tol=osg::tolerance(L.phase);

        t=now();
        double mv=0,pre=0,rel=0,raw=0;
        auto apply=[&](const V& x,V& y){
            double start=now();op.multiply(op.S,x,y);mv+=now()-start;
        };
        auto inverse=[&](const V& x,V& y){
            double start=now();level.apply(x,y);pre+=now()-start;
        };
        // Recompute in the original Schur matrix, independently of the
        // recurrence. Apply the same whitening to expose both diagnostics.
        auto verify=[&](const V& x){
            V e;
            op.multiply(L.H,op.decode(x),e);
            e-=L.rhs;
            raw=e.norm()/L.rhs.norm();
            for(int j=0;j<g.n;j++)
                e.segment<9>(9*j)=(op.W[j].transpose()*e.segment<9>(9*j)).eval();
            rel=e.norm()/op.rhs.norm();
            return raw<=tol && rel<=tol;
        };
        auto solution=osg::solve(op.rhs,apply,inverse,verify,tol);
        V x=op.decode(solution.x);
        int iterations=solution.it;
        bool fallback=!(L.slope(x)>0.);
        if(fallback){
            L.phase.shift=0;L.rhs=L.endpoint;
            op.project(L.rhs);
            solution=osg::solve(op.rhs,apply,inverse,verify,tol);
            iterations+=solution.it;
            x=op.decode(solution.x);
        }
        const double solve=now()-t;
        t=now();
        L.recover(x,points);
        const double slope=L.slope(x);
        const double pred=L.predicted(x,points,mu,solution.gain);
        if(!(slope>0 && pred>0 && isfinite(pred)))throw runtime_error("invalid direction");

        const double old=mu,last=energy;
        int back=0,zc=0,wc=0;
        feedback::Stats js;
        auto trial=[&](bool world,double h,State& out){
            if(world){
                worldTrial(g,s,out,x,points,h);
                wc++;
            }else{
                if(!zc)chart.form(g,s,x,points);
                chart.trial(g,s,out,x,h,h);
                zc++;
            }
            return feedback::score(g,s,out,L,js);
        };
        char path='R';
        for(;;){
            double h=ldexp(1.,-back);
            // Exact quadratic prediction for h times the original direction.
            double model=h*h*pred+2.*h*(1.-h)*slope;
            bool world=preferWorld;
            double val=trial(world,h,v);
            if(osg::refresh(last-val,model)){
                double alternative=trial(!world,h,alt);
                if(alternative<val){
                    val=alternative;world=!world;swap(v,alt);
                }
            }
            const double drop=last-val;
            if(osg::accept(drop,model)){
                swap(v,s);energy=val;preferWorld=world;path=world?'W':'Z';
                reset=osg::refresh(drop,model);
                mu=reset && drop<model ? 3.*mu : max(1e-10,mu/3.);
                break;
            }
            if(back==10){reset=osg::refresh(drop,model);mu*=3.;break;}
            ++back;
        }
        cap=reset?1.:L.phase.tau;
        const double post=now()-t;
        cout<<"step "<<i<<" "<<energy<<" "<<now()-start<<" "<<old<<" "<<path<<" "<<back<<" "
            <<iterations<<" "<<rel<<" "<<raw<<" "<<assembly<<" "<<setup<<" "<<solve<<" "
            <<post<<" "<<level.gain<<" "<<zc<<" "<<wc<<" 0 0 0 "<<anchor<<" "<<L.phase.tau
            <<" "<<L.phase.drift<<" "<<L.phase.alpha<<" "<<L.phase.shift<<" "<<tol<<" 0 0 0 0 0 "
            <<fallback<<" "<<pred<<" "<<slope<<" "<<pre<<" "<<mv<<" "<<js.active<<" "<<js.pulled
            <<" 0 "<<js.frozenGain<<" 0 "<<js.seconds<<" "<<solution.gain<<" "<<solution.last
            <<" "<<solution.tail<<endl;
    }

 double post=loss(g,s);
 if(!isfinite(post)||abs(post-energy)>1e-9*energy)throw runtime_error("SSE");
 const double finish=now()-start;
 osg::saveSolution(2,g.n,g.k,0.,post,[&](int i){
    const auto& c=s.c[i];
    return std::array<double,15>{c.R(0,0),c.R(0,1),c.R(0,2),c.R(1,0),c.R(1,1),c.R(1,2),
         c.R(2,0),c.R(2,1),c.R(2,2),c.C[0],c.C[1],c.C[2],c.f[0],c.f[1],c.f[2]};
 },[&](int j){const auto& p=s.p[j];return std::array<double,3>{p[0],p[1],p[2]};});
 cout<<"end "<<post<<" "<<finish<<endl;
 return osg::finishTarget(goal,post);
}catch(exception&e){cerr<<e.what()<<endl;return 1;}
