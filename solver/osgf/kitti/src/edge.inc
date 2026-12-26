// Rigid rotation around the patch origin and translation -> world increment.
    static M33 skew3(Vec a){
        M33 q;q<<0,-a.z,a.y,a.z,0,-a.x,-a.y,a.x,0;return q;
    }
    using Arr=Eigen::VectorXd;
    int niter=0;
    vector<double> leverage;
    struct Tile {
        int at,first,last;
        Eigen::MatrixXd l;
        Arr tmp;
    };
    vector<Tile> windows;
    Arr haloContribution;
    int width=8,halo=4;
    static inline long long tiles=0;
    static inline int largest=0;
    double gain=0,last=0,tail=0,windowSetup=0,iterTime=0;

    // Restrict to the active coordinates before a triangular solve. Each
    // masked axis also has an identity row/column in its local matrix.
    static void restrictTile(Tile& w,const Arr& r,const vector<int>* active){
        w.tmp=r.segment(w.at,w.l.rows());
        if(active)for(int i=w.at/6;i<w.last/6;i++)
            if(!(*active)[i])w.tmp.segment<6>(6*i-w.at).setZero();
        w.l.triangularView<Eigen::Lower>().solveInPlace(w.tmp);
    }
    // W_i = R_i^T L_i^{-T} [0;I]. Read the halo privately, write only
    // disjoint core coordinates when forming W^T r for the shared phase.
    Arr whitenWindows(const Arr& r,const vector<int>* active=nullptr){
        Arr y=Arr::Zero(r.size());
        #pragma omp parallel for if(windows.size()>24)
        for(auto& w:windows){
            restrictTile(w,r,active);
            int d=w.last-w.first;
            y.segment(w.first,d)=w.tmp.tail(d);
        }
        return y;
    }
    // Fixed window preconditioner. The left halos have disjoint supports
    // because halo<=width, and their transpose terms are added only at end.
    void applyWindows(const Arr& r,Arr& y,const vector<int>* active=nullptr){
        y.setZero(r.size());
        #pragma omp parallel for if(windows.size()>24)
        for(auto& w:windows){
            restrictTile(w,r,active);
            int d=w.last-w.first,h=w.first-w.at;
            w.tmp.head(h).setZero();
            w.l.transpose().triangularView<Eigen::Upper>().solveInPlace(w.tmp);
            y.segment(w.first,d)=w.tmp.tail(d);
            if(h)haloContribution.segment(w.at,h)=w.tmp.head(h);
        }
        y+=haloContribution;
        if(active)for(int j=0;j<int(active->size());j++)
            if(!(*active)[j])y.segment<6>(6*j).setZero();
    }
    // Private point contributions and anchor-velocity column in the
    // frozen coordinates. The second column is re-evaluated at every pull.
    vector<E3> flowPoint;vector<E6> flowGrad;
    osg::Phase phase;
    double cap=1,paa=0,pab=0,pbb=0,aa=0,ab=0,bb=0;
    double slope=0,predicted=0,pcgTol=0;
    int fallback=0;
    bool iterative(const Model& z,const State& s,const vector<int>* active=nullptr,bool reuse=false){
        auto iterStart=now();
        leverage.assign(z.n-1,0.);
        int n=z.n;
        // A patch still has global frame indices. Parallel work should
        // follow the number of incident observations, not the full rig size.
        const bool enoughWork=!active || z.marks>=30000;
        vector<M66> W(n),Vt(n);
        for(int i=0;i<n;i++){
            W[i].setIdentity();Vt[i].setIdentity();
            for(int k=0;k<3;k++)W[i].block<1,3>(k,0)=-col(s.c[i].R[k]).transpose();
            W[i].bottomLeftCorner<3,3>()=-skew3(s.c[i].C-s.c[0].C);
            Vt[i].bottomLeftCorner<3,3>()=-W[i].bottomLeftCorner<3,3>();
        }
        // Gauge invariance converts sums over two long suffixes into short
        // crossing sums. Store edge (i-1,j) at the old camera block (i,j).
        if(!reuse){
            // Independent column suffixes, followed by row prefixes over the track envelope.
            #pragma omp parallel if(enoughWork && n>300)
            {
            #pragma omp for
            for(int j=0;j<n-1;j++){
                M66 acc=M66::Zero();
                for(int i=j+offset[j+1]-offset[j]-1;i>j;i--){
                    acc.noalias()-=W[i].transpose()*block(i,j)*W[j];
                    block(i,j)=acc;
                }
            }
            #pragma omp for
            for(int i=1;i<n;++i){
                M66 prefix=M66::Zero();
                for(int j=std::max(0,i-z.span+1);j<i;++j)if(i<j+offset[j+1]-offset[j]){
                    prefix+=block(i,j);
                    block(i,j)=Vt[i].transpose()*prefix*Vt[j+1];
                }
            }
            }
        }
        auto toRelative=[&](const vector<E6>& gradWorld){
            Arr h(6*(n-1));E6 force=E6::Zero();
            for(int i=n-1;i>0;--i){
                force.noalias()-=W[i].transpose()*gradWorld[i];
                if(active && !(*active)[i-1])h.segment<6>(6*(i-1)).setZero();
                else h.segment<6>(6*(i-1))=Vt[i].transpose()*force;
            }
            return h;
        };
        Arr endpoint=toRelative(grad);
        if(!reuse){
            for(int j=0;j<n-1;j++){
                M66 A=block(j+1,j);
                block(j+1,j)=.5*(A+A.transpose());
                if(active && (*active)[j]){
                    Eigen::LLT<M66> llt(block(j+1,j));
                    if(llt.info()!=Eigen::Success)return false;
                    auto w=endpoint.segment<6>(j*6);
                    leverage[j]=w.dot(llt.solve(w));
                }
            }
            auto begin=now();
            if(width<=1 || halo<0 || halo>width)return false;
            haloContribution=Arr::Zero(endpoint.size());
            windows.clear();windows.resize((n-2+width)/width);
            int bad=0;
            #pragma omp parallel for reduction(|:bad) if(enoughWork && n>200)
            for(int start=0;start<n-1;start+=width){
                int stop=std::min(n-1,start+width);
                int j=std::max(0,start-halo);
                int len=stop-j;
                if(active && !std::count(active->begin()+start,active->begin()+stop,1))continue;
                Eigen::MatrixXd A=Eigen::MatrixXd::Zero(6*len,6*len);
                for(int c=j;c<j+len;c++)
                    for(int i=c;i<std::min(j+len,c+offset[c+1]-offset[c]-1);i++)
                        A.block<6,6>(6*(i-j),6*(c-j))=block(i+1,c);
                if(active)for(int i=j;i<j+len;i++)if(!(*active)[i]){
                    A.middleCols(6*(i-j),6).setZero();A.middleRows(6*(i-j),6).setZero();
                    A.block<6,6>(6*(i-j),6*(i-j)).setIdentity();
                }
                Eigen::LLT<Eigen::MatrixXd> llt(A);
                if(llt.info()!=Eigen::Success){bad=1;continue;}
                windows[start/width]={6*j,6*start,6*stop,llt.matrixL(),Arr(6*len)};
            }
            if(bad)return false;
            std::erase_if(windows,[](const Tile& w){return !w.l.size();});
            tiles+=windows.size();
            for(auto& w:windows)largest=std::max(largest,int(w.l.rows()/6));
            windowSetup+=elapsed(begin.w,now().w);
        }
        Arr rhs=endpoint;
        auto wa=whitenWindows(endpoint,active);
        if(reuse){
            Arr velocity=toRelative(flowGrad);
            auto wb=whitenWindows(velocity,active);
            aa=paa+wa.squaredNorm();
            ab=pab+wa.dot(wb);
            bb=pbb+wb.squaredNorm();
            phase=osg::phase(aa,ab,bb,cap);
            rhs.noalias()+=phase.shift*velocity;
        }else{
            paa=pab=pbb=pointGain;
            aa=ab=bb=pointGain+wa.squaredNorm();
            phase=osg::phase(aa,ab,bb);
        }
        // All linear iterations, energy decisions and residual stops
        // belong to the shared solver. This adapter supplies S and W W^T.
        auto apply=[&](const Arr& p,Arr& q){
            q.setZero(p.size());
            #pragma omp parallel for if(enoughWork && n>300)
            for(int j=0;j<n-1;j++){
                if(active && !(*active)[j])continue;
                auto t=p.segment<6>(6*j);
                auto a=q.segment<6>(6*j);
                for(int l=std::max(0,j-z.span);l<j;l++)
                    if(j+1<l+offset[l+1]-offset[l] && (!active||(*active)[l]))
                        a.noalias()+=block(j+1,l)*p.segment<6>(6*l);
                a.noalias()+=block(j+1,j)*t;
                for(int i=j+2;i<j+offset[j+1]-offset[j];i++){
                    if(active && !(*active)[i-1])continue;

                    a.noalias()+=block(i,j).transpose()*p.segment<6>(6*(i-1));
                }
            }
        };
        auto pre=[&](const Arr& r,Arr& y){applyWindows(r,y,active);};
        auto verify=[](const Arr& x){return x.allFinite();};
        for(int pass=0;pass<2;pass++){
            pcgTol=osg::tolerance(phase);
            auto result=osg::solve(rhs,apply,pre,verify,pcgTol);
            const auto& x=result.x;
            niter+=result.it;
            gain=result.gain;last=result.last;tail=result.tail;
            // The point block was solved exactly. A Galerkin step also
            // satisfies x^T S x = rhs^T x up to floating-point error.
            slope=paa+phase.shift*pab+endpoint.dot(x);
            double curvature=paa+phase.shift*(2*pab+phase.shift*pbb)+rhs.dot(x);
            predicted=2*slope-curvature;
            if(reuse && (!(slope>0) || !(predicted>0)) && phase.shift!=0.){
                phase.alpha=1.;phase.shift=0.;fallback++;rhs=endpoint;continue;
            }
            if(!(slope>0) || !std::isfinite(predicted))return false;
            E6 u=E6::Zero();
            for(int i=1;i<n;i++){
                u.noalias()+=Vt[i]*x.segment<6>(6*i-6);
                Eigen::Map<E6> out(g.data()+6*i);out=W[i]*u;
            }
            iterTime+=elapsed(iterStart.w,now().w);
            return x.allFinite();
        }
        return false;
    }
