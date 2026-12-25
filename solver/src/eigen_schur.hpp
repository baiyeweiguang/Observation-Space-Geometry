#pragma once
#include <Eigen/Core>
#include <Eigen/Cholesky>
#include <Eigen/SparseCholesky>
#include "solve.hpp"

namespace testba {
using E3 = Eigen::Vector3d;
using E6 = Eigen::Matrix<double,6,1>;
using M33 = Eigen::Matrix3d;
using M36 = Eigen::Matrix<double,3,6>;
using M66 = Eigen::Matrix<double,6,6>;
inline E3 col(Vec x){return {x.x,x.y,x.z};}
inline Vec vec(const E3& x){return {x[0],x[1],x[2]};}

struct Times {
    int systems=0,accepted=0,tests=0,k=0,refresh=0;
    double init=0,final=0,ms=0,build=0,linear=0,pack=0,move=0;
};

// Normalized stereo coordinates. Rotation acts on the left and C is a
// world-frame center, hence the last three columns are exactly -J_point.
struct StereoRow {
    M36 J;
    E3 residual;
    StereoRow(const Camera& c,Vec P,double b,Vec obs){
        Vec q=applyR(c.R,P-c.C);
        double iz=1./q.z,x=q.x*iz,y=q.y*iz,r=(q.x-b)*iz;
        residual=E3(x,y,r)-col(obs);
        J.leftCols<3>() << -x*y, 1+x*x, -y,
                            -1-y*y, x*y, x,
                            -r*y, 1+r*x, -y;
        J.block<1,3>(0,3)=col(iz*(x*c.R[2]-c.R[0])).transpose();
        J.block<1,3>(1,3)=col(iz*(y*c.R[2]-c.R[1])).transpose();
        J.block<1,3>(2,3)=col(iz*(r*c.R[2]-c.R[0])).transpose();
    }
};

// A fixed graph determines the block envelope. Each track is consecutive,
// so every lower block within a column's envelope belongs to a track.
// The first camera is omitted from the sparse system.
struct EigenSchur {
    using Sp=Eigen::SparseMatrix<double>;
    Sp S;
    Eigen::SimplicialLDLT<Sp,Eigen::Lower,Eigen::NaturalOrdering<int>> solver;
    vector<int> offset;
    vector<M66> blocks;
    vector<E6> grad,diag;
    vector<M36> crossH; // H_pc in measurement order
    vector<M33> inverseD;
    vector<E3> rhsP;
    V g;
    explicit EigenSchur(const Model& z):S(6*(z.n-1),6*(z.n-1)),offset(z.n+1),
        grad(z.n),diag(z.n),crossH(z.marks),inverseD(z.t.size()),rhsP(z.t.size()),g(6*z.n){
        vector<int> end(z.n);
        std::iota(end.begin(),end.end(),0);
        for(auto& t:z.t) end[t.p]=max(end[t.p],t.p+t.b);
        for(int i=1;i<z.n;i++)end[i]=max(end[i],end[i-1]);
        for(int i=0;i<z.n;i++){
            if(offset[i]+end[i]-i+1>7000000)throw std::runtime_error("Schur envelope too large");
            offset[i+1]=offset[i]+end[i]-i+1;
        }
        blocks.resize(offset.back());
        S.reserve(36*int(blocks.size()));
        for(int i=1;i<z.n;i++)for(int k=0;k<6;k++){
            int c=6*(i-1)+k;
            S.startVec(c);
            for(int r=c;r<6*end[i];r++)S.insertBack(r,c)=0.;
        }
        S.finalize();
        solver.analyzePattern(S);
    }
    M66& block(int i,int k){return blocks[offset[k]+i-k];}

    bool build(const Model& z,const State& s,double mu){
        for(auto& b:blocks)b.setZero();
        for(auto& a:grad)a.setZero();
        for(auto& a:diag)a.setZero();
        auto h=crossH.data();
        for(size_t j=0;j<z.t.size();++j){
            auto& t=z.t[j];
            M33 D=M33::Zero();
            E3 u=E3::Zero();
            for(auto& o:t.m){
                int f=o.frame;
                StereoRow a(s.c[f],s.P[j],z.B,o.meas);
                M66 A=a.J.transpose()*a.J;
                E6 v=a.J.transpose()*a.residual;
                grad[f]+=v;
                diag[f]+=A.diagonal();
                block(f,f)+=A;
                D+=A.bottomRightCorner<3,3>();
                u-=v.tail<3>();
                h[f-t.p]=-A.bottomRows<3>();
            }
            D.diagonal()+=mu*D.diagonal().cwiseMax(1e-14);
            Eigen::LLT<M33> llt(D);
            if(llt.info()!=Eigen::Success)return false;
            inverseD[j]=llt.solve(M33::Identity());
            rhsP[j].noalias()=inverseD[j]*u;
            for(int k=0;k<=t.b;k++){
                M36 w=inverseD[j]*h[k];
                grad[t.p+k].noalias()-=h[k].transpose()*rhsP[j];
                for(int i=k;i<=t.b;i++)
                    block(t.p+i,t.p+k).noalias()-=h[i].transpose()*w;
            }
            h+=t.m.size();
        }
        return true;
    }
    bool solveCamera(){
        Eigen::VectorXd rhs(S.rows());
        for(int i=1;i<int(grad.size());i++)rhs.segment<6>(6*(i-1))=-grad[i];
        Eigen::Map<Eigen::VectorXd> x(g.data()+6,S.rows());
        x=solver.solve(rhs);
        return solver.info()==Eigen::Success && x.allFinite();
    }
    bool factor(const Model& z,double mu){
        double *v=S.valuePtr();
        for(int i=1;i<z.n;i++){
            block(i,i).diagonal()+=mu*diag[i].cwiseMax(1e-14);
            for(int c=0;c<6;c++)
                for(int j=offset[i];j<offset[i+1];j++)
                    for(int r=j==offset[i]?c:0;r<6;r++)*v++=blocks[j](r,c);
        }
        solver.factorize(S);
        return solver.info()==Eigen::Success && (solver.vectorD().array()>0).all() && solveCamera();
    }
    void points(const Model& z,vector<Vec>& p)const{
        auto h=crossH.data();
        for(size_t j=0;j<z.t.size();j++){
            E3 a=E3::Zero();
            for(auto& ob:z.t[j].m)a.noalias()+=(*h++)*Eigen::Map<const E6>(g.data()+6*ob.frame);
            p[j]=vec(-rhsP[j]-inverseD[j]*a);
        }
    }
    static bool polish(const Model& z,const State& s,State& v){
        v.c=s.c;
        for(size_t j=0;j<z.t.size();j++){
            M33 D=M33::Zero();
            E3 u=E3::Zero();
            for(auto& o:z.t[j].m){
                StereoRow a(s.c[o.frame],s.P[j],z.B,o.meas);
                auto J=a.J.rightCols<3>();
                D.noalias()+=J.transpose()*J;
                u.noalias()+=J.transpose()*a.residual;
            }
            Eigen::LLT<M33> llt(D);
            if(llt.info()!=Eigen::Success)return false;
            v.P[j]=s.P[j]+vec(llt.solve(u));
        }
        return true;
    }
};
struct Six {Vec r{},c{};};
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

// Evaluate a new gradient in the original tangent coordinates. The stored
// point RHS accumulates corrections, so one backsolve returns the total step.
struct Corrector {
    vector<Six> fresh,base;
    template<bool pull> void run(const Model& z,const State& s,const State& v,
                                  EigenSchur& H,vector<Vec>& p){
        fresh.assign(z.n,{});base.assign(z.n,{});
        auto h=H.crossH.data();
        for(size_t j=0;j<z.t.size();j++){
            auto& t=z.t[j];
            Vec gp{};
            for(auto& ob:t.m){
                int f=ob.frame;
                StereoRow a(v.c[f],v.P[j],z.B,ob.meas);
                if constexpr(!pull)a.J=StereoRow(s.c[f],s.P[j],z.B,ob.meas).J;
                E6 d=a.J.transpose()*a.residual;
                auto& dst=pull?fresh[f]:base[f];
                dst.r=dst.r+vec(d.head<3>());
                dst.c=dst.c+vec(d.tail<3>());
                gp=gp-vec(d.tail<3>());
            }
            if constexpr(pull){
                int k=t.k;
                Vec u=s.u[j],y=v.u[j],m=applyR(v.c[k].R,gp);
                double r=u.z/y.z;
                double dz=y.z>1e-6?r*(m.z+y.x*m.x+y.y*m.y):0.;
                Vec a=r*Vec{m.x,m.y,dz-u.x*m.x-u.y*m.y};
                fresh[k].c=fresh[k].c+gp;
                fresh[k].r=fresh[k].r+(1./y.z)*cross(m,{y.x,y.y,1.});
                gp=applyT(s.c[k].R,a);
                base[k].c=base[k].c-gp;
                base[k].r=base[k].r+(1./u.z)*cross({u.x,u.y,1.},a);
            }
            E3 b=H.inverseD[j]*col(gp);
            H.rhsP[j]+=b;
            for(auto& ob:t.m){
                E6 d=(*h++).transpose()*b;
                auto& a=base[ob.frame];
                a.r=a.r-vec(d.head<3>());
                a.c=a.c-vec(d.tail<3>());
            }
        }
        if constexpr(pull)pullEdges(s,v,H.g,fresh,base);
        for(int i=1;i<z.n;i++)H.grad[i]<<col(base[i].r),col(base[i].c);
        V old=H.g;
        if(!H.solveCamera())throw std::runtime_error("camera correction failed");
        for(size_t i=6;i<H.g.size();++i)H.g[i]+=old[i];
        H.points(z,p);
    }
};
} // namespace testba
