#pragma once
// Hierarchical innovation: disjoint aggregates with nine shared coordinates.
// A sparse level is stored by LOWER off-diagonal blocks, diagonal is identity.
#include <memory>
struct Edge { int i,j; const M9* data; const M9& value()const{return *data;} };
struct Patch { int index=0; vector<int> v; D L,T; };
struct Level {
 int n,groups=0;
 vector<Patch> ps;
 vector<int> owner,pos;
 unique_ptr<Level> child;
 D root;
 double gain=0;
 V rhs,y,localTemp;
 // Seed by total squared coupling, then grow by squared coupling to the patch.
 void cluster(const vector<Edge>& es,int w){
    owner.assign(n,-1);pos.resize(n);
    vector<vector<pair<int,double>>> adj(n);
    vector<double> sum(n,0),score(n);
    for(auto &e:es){
        double a=e.value().squaredNorm();adj[e.i].emplace_back(e.j,a);adj[e.j].emplace_back(e.i,a);
        sum[e.i]+=a;sum[e.j]+=a;
    }
    vector<int> ind(n);iota(ind.begin(),ind.end(),0);
    stable_sort(ind.begin(),ind.end(),[&](int i,int j){return sum[i]>sum[j];});
    for(int at=0;at<n;){
        int u=ind[at++];if(owner[u]>=0)continue;
        int b=ps.size();ps.emplace_back();auto &p=ps.back();
        vector<int> touched;
        for(int t=0;t<w&&u>=0;t++){
            pos[u]=t;owner[u]=b;p.v.push_back(u);
            for(auto [v,s]:adj[u])if(owner[v]<0 && s>0){
               if(score[v]==0)touched.push_back(v);
               score[v]+=s;
            }
            double best=0;u=-1;
            for(int v:touched)if(owner[v]<0&&(score[v]>best||(score[v]==best&&v<u))){best=score[v];u=v;}
        }
        for(int v:touched)score[v]=0;
        int m=p.v.size()*9;p.L=D::Identity(m,m);
    }
    groups=ps.size();
 }
 Level(int N,const vector<Edge>& es,int w,const vector<M9>& signal):n(N){
   if(n<=w){
      root=D::Identity(9*n,9*n);
      for(auto&e:es)root.block<9,9>(9*e.i,9*e.j)=e.value();
      LLT<Ref<D>> d(root);
      if(d.info()!=Success)throw runtime_error("root");
      gain=-2*root.diagonal().array().log().sum();
      return;
   }
   cluster(es,w);
   for(auto&e:es)if(owner[e.i]==owner[e.j]){
       auto &p=ps[owner[e.i]];int i=9*pos[e.i],j=9*pos[e.j];
       p.L.block<9,9>(i,j)=e.value();p.L.block<9,9>(j,i)=e.value().transpose();
   }
   // Fixed harmonic extension, independent of the current right-hand side.
   const bool port=groups<n;
   vector<M9> U(n),next(groups),test(n,M9::Zero());
   vector<vector<int>> byRow(n);
   for(int k=0;k<(int)es.size();k++){
      const auto& e=es[k];
      if(owner[e.i]!=owner[e.j]){
         byRow[e.i].push_back(k);byRow[e.j].push_back(k);
      }
   }
   #pragma omp parallel for schedule(dynamic,8)
   for(int i=0;i<n;i++)for(int k:byRow[i]){
      const auto&e=es[k];
      if(i==e.i)test[i].noalias()+=e.value()*signal[e.j];
      else test[i].noalias()+=e.value().transpose()*signal[e.i];
   }
   for(auto& p:ps){
      LLT<Ref<D>> llt(p.L);
      if(llt.info()!=Success)throw runtime_error("cluster");
      gain-=2*p.L.diagonal().array().log().sum();
      if(!port)continue;
      const int m=p.L.rows();
      D Y(m,9),Z(m,9);
      for(int i:p.v){
         Y.middleRows<9>(9*pos[i])=test[i];
         Z.middleRows<9>(9*pos[i])=signal[i];
      }
      p.L.triangularView<Lower>().solveInPlace(Y);
      HouseholderQR<D> qr(Y);
      p.T=qr.householderQ()*D::Identity(m,9);
      D Z0=p.L.transpose().triangularView<Upper>()*Z;
      next[owner[p.v[0]]].noalias()=p.T.transpose()*Z0;
      D R=p.L.transpose().triangularView<Upper>().solve(p.T);
      for(int i:p.v)U[i]=R.middleRows<9>(9*pos[i]);
   }
   if(port){
     vector<Edge> co;
     // Sparse quotient, one entry for each pair of touching groups.
     vector<vector<int>> rows(groups);
     for(int r=0;r<(int)es.size();r++){
        auto&e=es[r];int a=owner[e.i],b=owner[e.j];
        if(a!=b)rows[max(a,b)].push_back(r);
     }
     vector<vector<int>> cols(groups);
     vector<vector<M9>> storage(groups);
     #pragma omp parallel for schedule(dynamic,1) if(groups>16)
     for(int a=0;a<groups;a++){
        // Reuse a thread-private table and reset only positions that were touched.
        thread_local vector<int> last;
        if((int)last.size()<groups)last.resize(groups,-1);
        auto& row=storage[a];
        for(int r:rows[a]){
          const auto&e=es[r];int i=e.i,j=e.j;
          if(owner[i]!=a)swap(i,j);
          int b=owner[j],k=last[b];
          if(k<0){k=last[b]=row.size();cols[a].push_back(b);row.push_back(M9::Zero());}
          M9 left;
          if(i==e.i)left.noalias()=U[i].transpose()*e.value();
          else left.noalias()=U[i].transpose()*e.value().transpose();
          row[k].noalias()+=left*U[j];
        }
        for(int b:cols[a])last[b]=-1;
     }
     for(int a=0;a<groups;a++)for(int k=0;k<(int)cols[a].size();k++)
       co.push_back({a,cols[a][k],&storage[a][k]});
     child=make_unique<Level>(groups,co,w,next);
     gain+=child->gain;
     rhs.resize(9*groups);y.resize(9*groups);
   }
   localTemp.resize(9*n);
   int idx=0;for(auto& p:ps){p.index=idx;idx+=p.L.rows();}
 }
 void apply(const V& r,V& out){
   out.resize(r.size());
   if(root.rows()){
      out=root.triangularView<Lower>().solve(r);
      root.transpose().triangularView<Upper>().solveInPlace(out);return;
   }
   #pragma omp parallel for schedule(static) if(groups>24)
   for(int b=0;b<groups;b++){
     auto&p=ps[b];int m=p.L.rows();auto t=localTemp.segment(p.index,m);
     for(int i:p.v)t.segment<9>(9*pos[i])=r.segment<9>(9*i);
     p.L.triangularView<Lower>().solveInPlace(t);
     if(child)rhs.segment<9>(9*b).noalias()=p.T.transpose()*t;

   }
   if(child)child->apply(rhs,y);
   #pragma omp parallel for schedule(static) if(groups>24)
   for(int b=0;b<groups;b++){
     auto&p=ps[b];int m=p.L.rows();auto t=localTemp.segment(p.index,m);
     if(child)t.noalias()+=p.T*(y.segment<9>(9*b)-rhs.segment<9>(9*b));
     p.L.transpose().triangularView<Upper>().solveInPlace(t);
     for(int i:p.v)out.segment<9>(9*i)=t.segment<9>(9*pos[i]);

   }
 }
};
