#pragma once
// Inverse-depth pullback for a BAL track, with fixed trial cameras.
// Coordinates in the anchor camera are (X/Z,Y/Z,1/Z). No depth sign is
// prescribed by BAL. Guard poles by evaluating the original observations.
namespace feedback {
struct Stats {
 long active=0,pulled=0;
 double frozenGain=0,seconds=0;
 void add(const Stats& a){
    active+=a.active;pulled+=a.pulled;
    frozenGain+=a.frozenGain;
 }
};
inline V3 transported(const M3& inverse,const M3& R0,const M3& R1,const V3& u,
                      const V3& w,const V3& gradient){
 // T=R1' (w_z/u_z) [I + (w-u)e3'/u_z] R0. Apply T G^{-1} T'.
 const double ratio=w.z()/u.z();
 V3 b=R1*gradient;
 b.z()+=(w-u).dot(b)/u.z();
 V3 a=R0*(inverse*(R0.transpose()*b));
 a+=(a.z()/u.z())*(w-u);
 return (ratio*ratio)*(R1.transpose()*a);
}
inline V3 lift(const V3& point,const Camera& c,const V3& d){
 const double z=c.R.row(2).dot(point-c.C);
 double denom=z-c.R.row(2).dot(d);
 if(!(abs(denom)>1e-12*abs(z)))return point;
 return point+(z/denom)*d;
}
inline double error(const Graph& g,const State& v,int j,const V3& q){
 double e=0;
 for(int h=g.off[j];h<g.off[j+1];h++){
    const auto& c=v.c[g.a[h]];
    e+=(project(c.R*(q-c.C),c.f)-g.y[h]).squaredNorm();
 }
 return isfinite(e)?e:INF;
}
// One frozen point correction per track. The trial cameras remain fixed.
inline double score(const Graph& g,const State& s,State& v,const Linear& L,Stats& stats){
 const double start=now();
 double cost[64]{};Stats blocks[64];
 #pragma omp parallel for schedule(dynamic,1)
 for(int k=0;k<64;k++){
    double sum=0;auto& r=blocks[k];
    for(int j=g.k*k/64;j<g.k*(k+1)/64;j++){
       V3& p=v.p[j];
       V3 b=V3::Zero();
       double val=0;
       for(int h=g.off[j];h<g.off[j+1];h++){
          Row row(v.c[g.a[h]],p,g.y[h]);
          b.noalias()-=row.B.transpose()*row.residual;
          val+=row.residual.squaredNorm();
       }
       const int a=g.anchor[j];
       const auto& c=s.c[a];const auto& t=v.c[a];
       const V3 u=c.R*(s.p[j]-c.C),w=t.R*(p-t.C);
       if(isfinite(val)&&abs(u.z())>1e-12&&abs(w.z())>1e-12){
          r.active++;
          V3 delta=transported(L.inv[j],c.R,t.R,u,w,b);
          V3 candidate=lift(p,t,delta);
          const double e=error(g,v,j,candidate);
          if(e<val){
             r.pulled++;r.frozenGain+=val-e;p=candidate;val=e;
          }
       }
       sum+=val;
    }
    cost[k]=sum;
 }
 for(auto& r:blocks)stats.add(r);
 stats.seconds+=now()-start;
 double e=accumulate(cost,cost+64,0.);
 return isfinite(e)?e:INF;
}
} // namespace feedback
