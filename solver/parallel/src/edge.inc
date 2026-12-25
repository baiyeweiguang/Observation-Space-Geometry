    // Rigid rotation around the patch origin and translation -> world increment.
    static M33 skew3(Vec a){
        M33 q;q<<0,-a.z,a.y,a.z,0,-a.x,-a.y,a.x,0;return q;
    }
    int niter=0;
    vector<double> leverage;
    // Principal submatrices of the edge operator. No coupling across tiles
    // enters the local factorizations. PCG still applies all couplings.
    struct Tile {
        int at,first,last;
        Eigen::MatrixXd l;
    };
    vector<Tile> windows;
    int width=16, halo=10, sweeps=2, passes=0;
    bool local=false;
    static inline long long visits=0,tiles=0,rounds=0;
    static inline int largest=0;
    double decrement=0,tail=0;
    bool iterative(const Model& z,const State& s,double tol,const vector<int>* active=nullptr,bool reuse=false){
        leverage.assign(z.n-1,0.);
        int n=z.n;
        vector<M66> W(n),Vt(n),P(n);
        for(int i=0;i<n;i++){
            W[i].setIdentity();Vt[i].setIdentity();
            for(int k=0;k<3;k++)W[i].block<1,3>(k,0)=-col(s.c[i].R[k]).transpose();
            W[i].bottomLeftCorner<3,3>()=-skew3(s.c[i].C-s.c[0].C);
            Vt[i].bottomLeftCorner<3,3>()=-W[i].bottomLeftCorner<3,3>();
        }
        // Gauge invariance converts sums over two long suffixes into short
        // crossing sums. Store edge (i-1,j) at the old camera block (i,j).
        if(!reuse)for(int j=0;j<n-1;j++){
            M66 acc=M66::Zero();
            for(int i=j+offset[j+1]-offset[j]-1;i>j;i--){
                acc.noalias()-=W[i].transpose()*block(i,j)*W[j];
                block(i,j)=acc;
                if(j && i<j-1+offset[j]-offset[j-1])block(i,j)+=block(i,j-1);
            }
        }
        Eigen::VectorXd rhs(6*(n-1));
        E6 force=E6::Zero();
        for(int i=n-1;i>0;--i){
            force.noalias()-=W[i].transpose()*grad[i];
            rhs.segment<6>(6*(i-1))=Vt[i].transpose()*force;
        }
        for(int j=0;j<n-1;j++){
            if(!reuse)for(int i=j+1;i<j+offset[j+1]-offset[j];i++)
                block(i,j)=Vt[i].transpose()*block(i,j)*Vt[j+1];
            if(active && !(*active)[j]){P[j].setZero();continue;}
            M66 A=block(j+1,j);
            block(j+1,j)=.5*(A+A.transpose());
            Eigen::LLT<M66> llt(block(j+1,j));
            if(llt.info()!=Eigen::Success)return false;
            P[j]=llt.solve(M66::Identity());
            auto w=rhs.segment<6>(j*6);
            leverage[j]=w.dot(P[j]*w);
        }
        if(!reuse && width>1 && (local || !active)){
            windows.clear();windows.resize((n-2+width)/width);
            int bad=0;
            #pragma omp parallel for reduction(|:bad) if(n>200)
            for(int start=0;start<n-1;start+=width){
                int stop=std::min(n-1,start+width);
                int j=local?std::max(0,start-halo):start;
                int len=(local?std::min(n-1,stop+halo):stop)-j;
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
                windows[start/width]={6*j,6*start,6*stop,llt.matrixL()};
            }
            if(bad)return false;
            std::erase_if(windows,[](const Tile& w){return !w.l.size();});
            tiles+=windows.size();
            for(auto& w:windows)largest=std::max(largest,int(w.l.rows()/6));
        }
        Eigen::VectorXd r=rhs,x=r*0.,y=r,p=r,q=r;
        double rho=0,rho0=0;
        for(int k=0;k<=200;k++){
            if(local){
                y.setZero();
                #pragma omp parallel for if(n>200)
                for(auto &w:windows){
                    Eigen::VectorXd t=r.segment(w.at,w.l.rows());
                    if(active)for(int i=w.at/6;i<(w.at+t.size())/6;i++)if(!(*active)[i])t.segment<6>(6*i-w.at).setZero();
                    w.l.triangularView<Eigen::Lower>().solveInPlace(t);
                    w.l.transpose().triangularView<Eigen::Upper>().solveInPlace(t);
                    y.segment(w.first,w.last-w.first)=t.segment(w.first-w.at,w.last-w.first);
                }
                if(k==0)rho0=r.dot(y);
                if(k>=sweeps || (k>0 && std::abs(r.dot(y))<=tol*tol*std::abs(rho0))){
                    decrement=rhs.dot(x);tail=std::abs(r.dot(y));break;
                }
                p=y;
            }else if(!windows.empty() && !active){
                y=r;
                #pragma omp parallel for if(n>200)
                for(auto &w:windows){
                    auto t=y.segment(w.at,w.l.rows());
                    w.l.triangularView<Eigen::Lower>().solveInPlace(t);
                    w.l.transpose().triangularView<Eigen::Upper>().solveInPlace(t);
                }
            }else for(int i=0;i<n-1;i++)y.segment<6>(6*i).noalias()=P[i]*r.segment<6>(6*i);
            if(!local){double rr=r.dot(y);
            if(k==0)rho0=rr;
            if(rr<=tol*tol*rho0||k==200){decrement=rhs.dot(x);tail=rr;break;}
            if(k==0)p=y;else p=y+(rr/rho)*p;
            rho=rr;}
            q.setZero();
            #pragma omp parallel for if(n>300)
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
            if(local){x+=p;r-=q;passes++;rounds++;continue;}
            double denom=p.dot(q);
            if(!(denom>0.))return false;
            double step=rho/denom;
            x+=step*p;r-=step*q;
            niter++;
        }
        E6 u=E6::Zero();
        for(int i=1;i<n;i++){
            u.noalias()+=Vt[i]*x.segment<6>(6*i-6);
            Eigen::Map<E6> out(g.data()+6*i);out=W[i]*u;
        }
        return x.allFinite();
    }
