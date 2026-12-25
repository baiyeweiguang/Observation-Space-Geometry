// One independent process per method. Diagnostics run outside the timed trials.
#define LOCAL_POLISH
#define DIAGNOSTIC
#include "single.cpp"

static void defect(const Model& z,const State& s){
    EigenSchur B(z);
    State trial=s;
    vector<Vec> p(z.t.size());
    if(!B.build(z,s,0.)||!B.factor(z,0.))throw runtime_error("first factorization");
    B.points(z,p);
    for(auto mode:{Search,Shift}){
        if(!update(z,s,B.g,p,mode,1.,trial))throw runtime_error("invalid full step");
        long double sum=0;
        for(size_t j=0;j<z.t.size();j++)for(auto& o:z.t[j].m){
            int i=o.frame;
            StereoRow a(s.c[i],s.P[j],z.B,o.meas);
            StereoRow b(trial.c[i],trial.P[j],z.B,o.meas);
            E6 d=Eigen::Map<const E6>(&B.g[6*i]);
            d.tail<3>()-=col(p[j]);
            sum+=(b.residual-a.residual-a.J*d).squaredNorm();
        }
        cout<<"defect "<<(mode==Search?"World":"Relative")<<" "<<sqrt(sum)<<" "<<loss(z,trial,false)<<endl;
    }
}

int main(int argc,char **argv)try{
    if(argc!=3)throw runtime_error("usage: compare graph.bin METHOD|defect");
    Model z;State s;loadGraph(argv[1],z,s);
    cout<<setprecision(17);
    string method=argv[2];
    if(method=="defect"){defect(z,s);return 0;}
    for(int i:{0,1,5,7})if(method==methodNames[i]){
        double initial=loss(z,s,false);
        if(!isfinite(initial))throw runtime_error("invalid start");
        malloc_trim(0);
        return once(z,s,i,1,initial);
    }
    throw runtime_error("unknown method");
}catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
