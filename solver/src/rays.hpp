#pragma once
#include "worldfast.hpp"
#include <memory>
#include <immintrin.h>
namespace testba {
#ifdef SINGLE_LANE
using Lane = double __attribute__((vector_size(8)));
#else
using Lane = double __attribute__((vector_size(64)));
#endif
constexpr int lanes=sizeof(Lane)/sizeof(double);
inline Lane fill(double v){return Lane{}+v;}
#ifdef SINGLE_LANE
inline double total(Lane v){return v[0];}
inline bool positive(Lane v){return v[0]>1e-10;}
#else
inline double total(Lane v){return _mm512_reduce_add_pd(v);}
inline bool positive(Lane v){return _mm512_cmp_pd_mask(v,fill(1e-10),_CMP_GT_OQ)==255;}
#endif
struct Rays {
    Lane x,y,z;
    Rays operator+(Rays b)const{return {x+b.x,y+b.y,z+b.z};}
    Rays operator-(Rays b)const{return {x-b.x,y-b.y,z-b.z};}
};
inline Rays operator*(Lane a,Rays b){return {a*b.x,a*b.y,a*b.z};}
inline Lane inner(Rays a,Rays b){return a.x*b.x+a.y*b.y+a.z*b.z;}
inline Rays wedge(Rays a,Rays b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
inline void insert(Rays& a,int k,Vec v){a.x[k]=v.x;a.y[k]=v.y;a.z[k]=v.z;}
inline Vec pick(Rays a,int k){return {a.x[k],a.y[k],a.z[k]};}
struct Frame {
    Rays row[3];
    Rays mul(Rays v)const{return {inner(row[0],v),inner(row[1],v),inner(row[2],v)};}
    Rays rev(Rays v)const{return v.x*row[0]+v.y*row[1]+v.z*row[2];}
    void put(int i,const Rot& A){for(int j=0;j<3;j++)insert(row[j],i,A[j]);}
};
struct Twin{
    Frame a,b;
    Rays l,r;
    Lane scale;
    void put(int i,const Edge& e,const Edge& f){
        a.put(i,e.A);b.put(i,f.A);insert(l,i,e.d);insert(r,i,f.d);scale[i]=e.s;
    }
};
struct Pix{
    Lane x[6],w;
};
struct RaysPair{
    Rays left,right;
    RaysPair(const Twin& g,Rays X){
        Rays p{X.x,X.y,fill(1.)};
        left=g.a.rev(p)+X.z*g.l;
        right=g.b.mul(p-(X.z*g.scale)*g.r);
    }
    Lane error(const Pix& m,Rays X)const{
        Lane a=1./left.z, b=1./right.z;
        auto sq=[](Lane x){return x*x;};
        return m.w*(sq(X.x-m.x[2])+sq(X.y-m.x[3])+sq(left.x*a-m.x[0])+sq(left.y*a-m.x[1])
               +sq(right.x*b-m.x[4])+sq(right.y*b-m.x[5]));
    }
};
struct Jet {
    Rays B[4];
    Lane l[2][5],r[2][6],e[4],ex,ey;
    Jet(const Twin& g,const Pix& t,Rays X){
        Rays w{X.x,X.y,fill(1.)};
        RaysPair p(g,X);
        Lane a=1./p.left.z,b=1./p.right.z;
        ex=X.x-t.x[2];ey=X.y-t.x[3];
        #pragma GCC unroll 2
        for(int i=0;i<2;i++){
            Lane x=(i?p.left.y:p.left.x)*a,y=(i?p.right.y:p.right.x)*b;
            e[i]=x-t.x[i];e[i+2]=y-t.x[i+4];
            Rays u{i?Lane{}:a,i?a:Lane{},-x*a},v{i?Lane{}:b,i?b:Lane{},-y*b};
            auto h=g.a.mul(u), k=g.b.rev(v);
            Lane d=inner(k,g.r),s=-X.z*g.scale;
            B[i]={h.x,h.y,inner(g.l,u)};B[i+2]={k.x,k.y,-d*g.scale};
            auto j=wedge(h,w),f=wedge(p.right,v);
            l[i][0]=j.x;l[i][1]=j.y;l[i][2]=j.z;l[i][3]=X.z*u.y;l[i][4]=X.z*u.z;
            r[i][0]=-d*X.z;r[i][1]=f.x;r[i][2]=f.y;r[i][3]=f.z;r[i][4]=s*k.y;r[i][5]=s*k.z;
        }
    }
};
// Inverse point normal with two unit anchor rows. Cofactors are safe on the
// short, nondegenerate fixtures. Reject a failed pivot or invalid trial.
struct Pinv{
    Lane a,b,c,d,e,f;
    explicit Pinv(const Jet& J){
        Lane A=fill(1.),B{},C{},D=fill(1.),E{},F{};
        #pragma GCC unroll 4
        for(int i=0;i<4;i++){
            Rays p=J.B[i];
            A+=p.x*p.x;B+=p.x*p.y;C+=p.x*p.z;D+=p.y*p.y;E+=p.y*p.z;F+=p.z*p.z;
        }
        Lane ac=D*F-E*E,bc=C*E-B*F,cc=B*E-C*D;
        Lane det=A*ac+B*bc+C*cc;
        if(!positive(det))throw std::runtime_error("short point degenerate");
        Lane w=1./det;
        a=ac*w;b=bc*w;c=cc*w;d=(A*F-C*C)*w;e=(B*C-A*E)*w;f=(A*D-B*B)*w;
    }
    Rays mul(Rays v)const{return {a*v.x+b*v.y+c*v.z,b*v.x+d*v.y+e*v.z,c*v.x+e*v.y+f*v.z};}
};
struct Fold {
    // Lower triangle for eleven camera coordinates and the residual.
    Lane H[78];
    static constexpr int id(int i,int j){return i*(i+1)/2+j;}
    void add(const Jet& j,const Pix& obs){
        Pinv G(j);
        Lane W[4][4],z[4];
        #pragma GCC unroll 4
        for(int i=0;i<4;i++){
            Rays v=G.mul(j.B[i]);
            #pragma GCC unroll 4
            for(int k=0;k<4;k++)W[i][k]=obs.w*(fill(i==k?1.:0.)-inner(v,j.B[k]));
            z[i]=j.e[i]-j.B[i].x*j.ex-j.B[i].y*j.ey;
        }
        // q = W z. Each camera variable touches exactly two outer rows.
        Lane q[4];
        #pragma GCC unroll 4
        for(int i=0;i<4;i++)q[i]=W[i][0]*z[0]+W[i][1]*z[1]+W[i][2]*z[2]+W[i][3]*z[3];
        H[77]+=q[0]*z[0]+q[1]*z[1]+q[2]*z[2]+q[3]*z[3];
        #pragma GCC unroll 5
        for(int i=0;i<5;i++){
            Lane a=j.l[0][i],b=j.l[1][i];
            Lane u=W[0][0]*a+W[1][0]*b,v=W[0][1]*a+W[1][1]*b;
            #pragma GCC unroll 5
            for(int k=0;k<=i;k++)H[id(i,k)]+=u*j.l[0][k]+v*j.l[1][k];
            H[66+i]+=a*q[0]+b*q[1];
        }
        #pragma GCC unroll 6
        for(int i=0;i<6;i++){
            Lane a=j.r[0][i],b=j.r[1][i];
            Lane u=W[2][0]*a+W[3][0]*b,v=W[2][1]*a+W[3][1]*b;
            #pragma GCC unroll 5
            for(int k=0;k<5;k++)H[id(5+i,k)]+=u*j.l[0][k]+v*j.l[1][k];
            u=W[2][2]*a+W[3][2]*b;v=W[2][3]*a+W[3][3]*b;
            #pragma GCC unroll 6
            for(int k=0;k<=i;k++)H[id(5+i,5+k)]+=u*j.r[0][k]+v*j.r[1][k];
            H[71+i]+=a*q[2]+b*q[3];
        }
    }
};
inline Rays pointStep(const Jet& j,const Lane* x){
    Pinv G(j);
    Rays h{j.ex,j.ey,Lane{}};
    #pragma GCC unroll 2
    for(int i=0;i<2;i++){
        Lane a=j.e[i],b=j.e[i+2];
        #pragma GCC unroll 5
        for(int k=0;k<5;k++)a+=j.l[i][k]*x[k];
        #pragma GCC unroll 6
        for(int k=0;k<6;k++)b+=j.r[i][k]*x[k+5];
        h=h+a*j.B[i]+b*j.B[i+2];
    }
    return G.mul(h);
}
} // namespace
