#pragma once
#include "model.hpp"
namespace testba {
// Active-set update for nearly infinite landmarks. Eliminate the two
// anchor-image coordinates first so a previously clamped depth can move.
int releaseDepth(const Model& z,State& s){
    int visits=0;
    for(int j=0;j<int(s.P.size());j++){
        if(s.u[j].z>1.e-4)continue;
        visits++;
        const auto& t=z.t[j];const auto& a=s.c[t.k];double scale=s.L[t.p];
        Vec old=s.u[j],x=old;
        auto eval=[&](Vec u,double* H){
            double val=0;
            for(auto& m:t.m){
                const auto& b=s.c[m.frame];Vec dist=(1./scale)*(a.C-b.C);
                auto q=applyR(b.R,applyT(a.R,{u.x,u.y,1.})+u.z*dist);
                if(!(q.z>1e-10))return inf;
                double inv=1/q.z;
                for(int k=0;k<2;k++){
                    double y=(k?q.y:q.x)*inv,r=y-(k?m.meas.y:m.meas.x);
                    val+=r*r;if(H==nullptr)continue;
                    Vec w=inv*(b.R[k]-y*b.R[2]);
                    Vec v{dot(w,a.R[0]),dot(w,a.R[1]),dot(w,dist)};
                    H[0]+=v.x*v.x;H[1]+=v.y*v.x;H[2]+=v.y*v.y;
                    H[3]+=v.z*v.x;H[4]+=v.z*v.y;H[5]+=v.z*v.z;
                    H[6]+=r*v.x;H[7]+=r*v.y;H[8]+=r*v.z;
                }
            }
            return val;
        };
        double before=inf;
        for(int i=0;i<2;i++){
            double h[9]{};
            double cost=eval(x,h);if(!i)before=cost;
            double d=h[0]*h[2]-h[1]*h[1];if(!(d>0)||!(cost<inf))break;
            double ax=(h[2]*h[3]-h[1]*h[4])/d,ay=(h[0]*h[4]-h[1]*h[3])/d;
            double bx=(h[2]*h[6]-h[1]*h[7])/d,by=(h[0]*h[7]-h[1]*h[6])/d;
            double k=h[5]-h[3]*ax-h[4]*ay,g=h[8]-h[3]*bx-h[4]*by;
            double y=k>1e-20?max(1.e-6,x.z-g/k):x.z;
            x={x.x-bx-ax*(y-x.z),x.y-by-ay*(y-x.z),y};
        }
        if(eval(x,nullptr)<before){
            s.u[j]=x;s.P[j]=a.C+(scale/x.z)*applyT(a.R,{x.x,x.y,1});
        }
    }
    return visits;
}
}
