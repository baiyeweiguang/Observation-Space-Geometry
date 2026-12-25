#pragma once
#include "world8.hpp"
namespace testba {
struct Six {Vec r{},c{};};
inline Rays rot8(const Rot& R,Rays q){
    auto row=[&](Vec u){return u.x*q.x+u.y*q.y+u.z*q.z;};
    return {row(R[0]),row(R[1]),row(R[2])};
}
inline Vec reduce8(Rays v,Lane w){return {total(v.x*w),total(v.y*w),total(v.z*w)};}
inline Rays bundle(const Cluster& a,const vector<Vec>& u){
    Rays r{};
    for(int k=0;k<8;k++)insert(r,k,u[a.j[k<a.m?k:0]]);
    return r;
}
// Transpose of the edge decoder at the trial, followed by the
// transpose of the base encoder. The base pose is fixed.
void pullEdges(const State& s,const State& v,const V& step,vector<Six>& fresh,vector<Six>& base){
    for(int i=int(s.e.size())-1;i>=0;--i){
        const Edge &t=v.e[i],&b=s.e[i];
        Vec ga=fresh[i+1].r,gb=applyR(v.c[i].R,fresh[i+1].c);
        fresh[i].r=fresh[i].r+applyT(t.A,ga)+cross(gb,t.d);
        fresh[i].c=fresh[i].c+fresh[i+1].c;
        Vec u=.5*(at(step.data()+6*i+6)-applyR(b.A,at(step.data()+6*i)));
        Vec a=(1./(1.+dot(u,u)))*(ga-cross(u,ga));
        Vec w=applyT(s.c[i].R,gb);
        base[i+1].r=base[i+1].r+a;
        base[i+1].c=base[i+1].c+w;
        base[i].r=base[i].r-applyT(b.A,a)+cross(b.d,gb);
        base[i].c=base[i].c-w;
    }
}
struct Corrector {
    vector<Vec> bias;
    vector<Rays> crossRows;
    vector<Six> fresh,base;
    // At fixed base s, solve H_s c = -g at current trial v.
    // Frozen uses J_s^T r_v. Pullback uses D(r o Shift_s)^T r_v.
    // bias accumulates D_j^{-1} g_j for the point backsubstitution.
    template<bool pull> void run(const Model& z,const State& s,const State& v,W8& w,
                              Border& H,vector<Vec>& p,bool first){
        bias.resize(z.t.size());crossRows.resize(6*z.span);
        fresh.assign(z.n,{});base.assign(z.n,{});
        for(const Cluster& a:w.b){
            Rays P=w.batch(a,s),Y=w.batch(a,v),gp{};
            Lane A{},B{},C{},D{},E{},F{};
            for(int j=0;j<a.len;++j){
                int f=a.start+j;
                Lane J[3][7],T[3][7];
                const auto& o=w.pix[a.offset+j];
                w.rows<true>(s.c[f],z.B,P,o,J);
                if constexpr(pull)w.rows<true>(v.c[f],z.B,Y,o,T);
                else {
                    auto q=w.project(v.c[f],Y);Lane d=1./q.z;
                    J[0][6]=q.x*d-o.x;J[1][6]=q.y*d-o.y;J[2][6]=(q.x-z.B)*d-o.z;
                }
                auto K=pull?T:J;
                auto prod=[&](int i,int k){
                    return J[0][i]*J[0][k]+J[1][i]*J[1][k]+J[2][i]*J[2][k];
                };
                auto grad=[&](int i){
                    return K[0][i]*K[0][6]+K[1][i]*K[1][6]+K[2][i]*K[2][6];
                };
                auto& dst=pull?fresh[f]:base[f];
                Rays g{grad(3),grad(4),grad(5)};
                gp=gp-g;
                dst.c=dst.c+reduce8(g,a.use);
                dst.r=dst.r+reduce8({grad(0),grad(1),grad(2)},a.use);
                A+=prod(3,3);B+=prod(3,4);C+=prod(3,5);
                D+=prod(4,4);E+=prod(4,5);F+=prod(5,5);
                #pragma GCC unroll 6
                for(int i=0;i<6;i++)crossRows[6*j+i]={prod(i,3),prod(i,4),prod(i,5)};
            }
            if constexpr(pull){
                int k=a.start+a.len/2;
                Rays u=bundle(a,s.u),t=bundle(a,v.u);
                Rays m=rot8(v.c[k].R,gp);
                Lane r=u.z/t.z;
                Lane zgrad=r*(m.z+t.x*m.x+t.y*m.y);
                // A clamped inverse depth has zero derivative in its saturated direction.
                zgrad=_mm512_maskz_mov_pd(_mm512_cmp_pd_mask(t.z,fill(1e-6),_CMP_GT_OQ),zgrad);
                Rays h=r*Rays{m.x,m.y,zgrad-u.x*m.x-u.y*m.y};
                fresh[k].c=fresh[k].c+reduce8(gp,a.use);
                fresh[k].r=fresh[k].r+reduce8((1./t.z)*wedge(m,{t.x,t.y,fill(1.)}),a.use);
                gp=rot8(transpose(s.c[k].R),h);
                base[k].c=base[k].c-reduce8(gp,a.use);
                base[k].r=base[k].r+reduce8((1./u.z)*wedge({u.x,u.y,fill(1.)},h),a.use);
            }
            // Solve the undamped base point block and eliminate the new point RHS.
            Lane ax=1./A,bx=B*ax,cx=C*ax,dy=1./(D-bx*B),ey=(E-bx*C)*dy;
            Lane fz=1./(F-cx*C-ey*(E-bx*C));
            Lane y=gp.y-bx*gp.x,hz=(gp.z-cx*gp.x-ey*y)*fz;
            y=y*dy-ey*hz;
            Rays h{ax*gp.x-bx*y-cx*hz,y,hz};
            for(int i=0;i<a.m;++i){
                auto& b=bias[a.j[i]];b=first?pick(h,i):b+pick(h,i);
            }
            h=a.use*h;
            for(int j=0;j<a.len;++j){
                auto& d=base[a.start+j];
                auto g=[&](int i){return total(inner(h,crossRows[j*6+i]));};
                d.r=d.r+Vec{g(0),g(1),g(2)};d.c=d.c+Vec{g(3),g(4),g(5)};
            }
        }
        if constexpr(pull)pullEdges(s,v,H.g,fresh,base);
        V old=H.g;
        std::fill_n(H.g.data(),6,0.);
        for(int f=1;f<z.n;++f){
            put(H.g.data()+6*f,base[f].r);put(H.g.data()+6*f+3,base[f].c);
        }
        reuseFactor(H);
        for(size_t i=0;i<H.g.size();i++)H.g[i]+=old[i];
        w.points<true>(z,s,H,p,0);
        for(size_t i=0;i<p.size();i++)p[i]=p[i]-bias[i];
    }
};
}
