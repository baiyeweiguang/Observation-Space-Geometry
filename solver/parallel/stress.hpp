// Rigid stress represented by its action S=L P on the old cloud.
// The contraction with a compatible tangent uses only S, not a dense L.
struct Balance {
    double n=0;E3 p=E3::Zero(),f=E3::Zero(),m=E3::Zero();M33 H=M33::Zero();
    Vec mean{},axis{},force{};
    void add(Vec a,Vec b){
        E3 x=col(a);p+=x;f+=col(b);m+=col(cross(a,b));
        H.noalias()+=x*x.transpose();n++;
    }
    void solve(){
        if(n==0)return;
        H.noalias()-=(p*p.transpose())/n;
        M33 inertia=H.trace()*M33::Identity()-H;
        mean=vec(p/n);force=vec(f/n);
        Eigen::LLT<M33> l(inertia);
        if(l.info()!=Eigen::Success)throw runtime_error("singular shared cloud");
        axis=vec(l.solve(m-col(cross(mean,vec(f)))));
    }
    Vec project(Vec x,Vec w)const{return w-force-cross(axis,x-mean);}
};
static void stressStep(const Model& z,const State& s,const State& v,EigenSchur& H,vector<Vec>& p,Corrector& corr,double rigid,double rational){
    const auto& g=H.g;
    vector<Vec> omega(z.n),dc(z.n);
    for(int i=0;i<z.n;i++){omega[i]=applyT(s.c[i].R,at(g.data()+6*i));dc[i]=at(g.data()+6*i+3);}
    vector<Balance> edges(z.n-1);
    vector<Vec> forces(z.marks);
    vector<vector<Balance>> parts(H.slices.size());
    // Back-substitution makes the predicted residual stationary in each point.
    // Project the remaining force and moment imbalance separately at each edge.
    #pragma omp parallel for schedule(dynamic,1) if(z.marks>16000)
    for(int w=0;w<int(H.slices.size());w++){
        auto part=H.slices[w];auto q=forces.data()+part.mark;
        auto& edge=parts[w];edge.resize(part.hi-part.lo+1);
        for(size_t j=part.a;j<part.b;j++){
        auto& t=z.t[j];Vec suffix{};
        for(int k=t.b;k>0;k--){
            int i=t.p+k;
            StereoRow a(s.c[i],s.P[j],z.B,t.m[k].meas);
            E6 xi=Eigen::Map<const E6>(g.data()+6*i);xi.tail<3>()-=col(p[j]);
            E3 rn=a.residual+a.J*xi;
            suffix=suffix-vec(a.J.rightCols<3>().transpose()*rn);
            q[k-1]=suffix;edge[i-1-part.lo].add(s.P[j]-s.c[i].C,suffix);
        }
        q+=t.b+1;
    }
    }
    for(size_t w=0;w<H.slices.size();w++){
        auto part=H.slices[w];
        for(int i=part.lo;i<part.hi;i++){
            auto& e=edges[i];auto& a=parts[w][i-part.lo];
            e.n+=a.n;e.p+=a.p;e.f+=a.f;e.m+=a.m;e.H+=a.H;
        }
    }
    for(auto& e:edges)e.solve();
    struct Total{vector<E6> grad; double dp=0,kr=0,kp=0;};
    vector<Total> totals(H.slices.size());
    for(auto& gg:H.grad)gg.setZero();
    corr.dp=0;double kr=0,kp=0;
    #pragma omp parallel for schedule(dynamic,1) if(z.marks>16000)
    for(int w=0;w<int(H.slices.size());w++){
        auto part=H.slices[w];auto q=forces.data()+part.mark;
        auto h=H.crossH.data()+part.mark;auto& out=totals[w];
        out.grad.assign(part.hi-part.lo+1,E6::Zero());
        for(size_t j=part.a;j<part.b;j++){
        auto& t=z.t[j]; Vec gp{},prev{},carry{};
        for(int k=0;k<=t.b;k++){
            int i=k+t.p;auto& c=s.c[i];Vec X=s.P[j]-c.C;
            Vec x=p[j]-dc[i]+cross(omega[i],X);
            Vec sigma{},a{},b{};
            if(k<t.b){
                sigma=edges[i].project(s.P[j]-s.c[i+1].C,q[k]);
                Vec om=omega[i+1]-omega[i];
                a=.5*rigid*cross(sigma,om);
                Vec next=p[j]-dc[i+1]+cross(omega[i+1],s.P[j]-s.c[i+1].C);
                Vec y=.5*(x+next);
                b=rigid*cross(y,sigma);
                out.kr+=2.*dot(om,b);
                out.grad[i+1-part.lo].head<3>()+=col(applyR(s.c[i+1].R,b));
            }
            Vec f=prev-sigma, depth=(-1./dot(c.R[2],X))*c.R[2];
            Vec rat=rational*(dot(f,x)*depth+dot(depth,x)*f);
            out.kp+=dot(x,rat);
            Vec u=carry+a+rat;
            carry=a;prev=sigma;
            StereoRow base(c,s.P[j],z.B,t.m[k].meas);
            StereoRow fresh(v.c[i],v.P[j],z.B,t.m[k].meas);
            E6 grad=base.J.transpose()*fresh.residual;
            gp=gp+u-vec(grad.tail<3>());
            grad.head<3>()+=col(applyR(c.R,cross(X,u)-b));
            grad.tail<3>()-=col(u);
            out.grad[i-part.lo]+=grad;
        }
        E3 b=H.inverseD[j]*col(gp);
        out.dp+=b.dot(col(gp));H.rhsP[j]+=b;
        for(auto& ob:t.m)out.grad[ob.frame-part.lo].noalias()-=(*h++).transpose()*b;
        q+=t.b+1;
    }
    }
    for(size_t w=0;w<totals.size();w++){
        auto& t=totals[w];auto part=H.slices[w];
        corr.dp+=t.dp;kr+=t.kr;kp+=t.kp;
        for(int i=part.lo;i<=part.hi;i++)H.grad[i]+=t.grad[i-part.lo];
    }
    cout<<"shape "<<kr<<" "<<kp<<"\n";
    V old=H.g;
    if(!H.iterative(z,s,corr.ctol,nullptr,true))throw runtime_error("shape solve");
    for(size_t i=6;i<H.g.size();++i)H.g[i]+=old[i];
    H.points(z,p);
}
static void perturb(const Model& z,State& s,double level,int seed){
    if(level==0)return;
    mt19937 rng(seed);
    uniform_real_distribution<double> U(-1.,1.);
    auto noise=[&](){return Vec{U(rng),U(rng),U(rng)};};
    for(auto& e:s.e){
        e.A=rotate(e.A,(.003*level)*noise());
        e.d=e.d+(.03*level)*noise();
    }
    for(auto& u:s.u){
        Vec v=noise();u.x+=.002*level*v.x;u.y+=.002*level*v.y;u.z*=exp(.08*level*v.z);
    }
    if(!s.global(z))throw runtime_error("invalid initial depth");
}
