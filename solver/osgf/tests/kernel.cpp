// Component check of the packed assembly only. No optimization iterations.
#include "../control.hpp"
#include "graph.hpp"
int main(int argc,char**argv) try{
    if(argc!=2)throw runtime_error("kernel graph.bin");
    Model z; State s; loadGraph(argv[1],z,s);
    EigenSchur h(z);
    if(!h.edgeBuild(z,s))throw runtime_error("assembly");
    double maxGrad=0,maxBlock=0,maxInv=0,maxRhs=0;
    vector<E6> grad(z.n,E6::Zero());
    vector<M66> blocks(h.blocks.size(),M66::Zero());
    vector<M36> H(z.span);
    auto err=[](const auto& a,const auto& b){
      double t=(a-b).norm()/(1.+b.norm());
      if(!isfinite(t))throw runtime_error("nonfinite");
      return t;
    };
    for(size_t j=0;j<z.t.size();++j){
        auto& t=z.t[j];M33 G=M33::Zero();E3 u=E3::Zero();
        for(auto& o:t.m){
            int f=o.frame;
            StereoRow row(s.c[f],s.P[j],z.B,o.meas);
            E6 v=row.J.transpose()*row.residual;
            grad[f]+=v;u-=v.tail<3>();
            H[f-t.p].noalias()=-row.J.rightCols<3>().transpose()*row.J;
            G-=H[f-t.p].rightCols<3>();
        }
        M33 inv=G.llt().solve(M33::Identity());
        E3 r=inv*u;
        maxInv=max(maxInv,err(h.inverseD[j],inv));maxRhs=max(maxRhs,err(h.rhsP[j],r));
        for(int k=0;k<=t.b;++k){
            grad[t.p+k]-=H[k].transpose()*r;
            M36 v=inv*H[k];
            for(int i=k+1;i<=t.b;i++)blocks[h.offset[t.p+k]+i-k].noalias()-=H[i].transpose()*v;
        }
    }
    for(int i=0;i<z.n;i++)maxGrad=max(maxGrad,err(h.grad[i],grad[i]));
    for(size_t i=0;i<blocks.size();i++)maxBlock=max(maxBlock,err(h.blocks[i],blocks[i]));
    cout<<setprecision(12)<<"tracks "<<z.t.size()<<" observations "<<z.marks<<" camera_rhs "<<maxGrad<<" block "<<maxBlock<<" inverse "<<maxInv<<" point_rhs "<<maxRhs<<endl;
    if(max({maxGrad,maxBlock,maxInv,maxRhs})>1e-6)throw runtime_error("component error");
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}
