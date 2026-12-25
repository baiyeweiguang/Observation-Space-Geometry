// Independent dense, finite-difference check for a small stereo graph.
// No KITTI data or CPU-specific intrinsics are required.
#include "src/eigen_schur.hpp"
#include <iostream>

using namespace testba;
using Eigen::MatrixXd;
using Eigen::VectorXd;

static void require(bool ok,const char* message){
    if(!ok)throw std::runtime_error(message);
}

static void fixture(Model& z,State& s){
    z.n=4;z.B=.54;z.base=1;z.span=4;
    Rot I{Vec{1,0,0},Vec{0,1,0},Vec{0,0,1}};
    for(int i=0;i<z.n;i++)
        s.c.push_back({rotate(I,{.001*i,.01*i,0}),{.2*i,.02*i,.03*i}});
    for(int j=0;j<24;j++){
        Vec P{.33*(j%6-3),.52*(j/6-2),4.+.37*(j%7)};
        Track t;
        t.p=j%2;t.b=3-t.p-(j%3==0);t.k=t.p+(t.b+1)/2;
        for(int i=t.p;i<=t.p+t.b;i++){
            auto c=s.c[i];
            Vec q=applyR(c.R,P-c.C);
            t.m.push_back({i,(1./q.z)*Vec{q.x,q.y,q.x-z.B}});
            ++z.marks;
        }
        z.t.push_back(t);
        s.P.push_back(P+Vec{.012,-.009,.02});
    }
    s.c[1].C.x+=.025;
    s.c[3].R=rotate(s.c[3].R,{.003,-.004,.002});
    require(s.local(z),"local coordinates");
}

int main()try{
    Model z;State s;
    fixture(z,s);
    int m=6*(z.n-1),n=m+3*int(z.t.size());
    auto residual=[&](const VectorXd& x,Method method){
        V g(m+6);
        std::copy_n(x.data(),m,g.data()+6);
        vector<Vec> p(z.t.size());
        for(int j=0;j<int(p.size());j++)p[j]=at(x.data()+m+3*j);
        State v=s;
        require(update(z,s,g,p,method,1.,v),"invalid test update");
        VectorXd r(3*z.marks);
        int row=0;
        for(size_t j=0;j<p.size();j++)for(auto& o:z.t[j].m){
            auto& c=v.c[o.frame];
            Vec q=applyR(c.R,v.P[j]-c.C);
            r.segment<3>(row)=col((1./q.z)*Vec{q.x,q.y,q.x-z.B}-o.meas);
            row+=3;
        }
        return r;
    };
    auto derivative=[&](const VectorXd& x,Method method){
        MatrixXd J(3*z.marks,n);
        constexpr double h=1e-6;
        for(int i=0;i<n;i++){
            VectorXd d=h*VectorXd::Unit(n,i);
            J.col(i)=(residual(x+d,method)-residual(x-d,method))/(2*h);
        }
        return J;
    };
    VectorXd zero=VectorXd::Zero(n);
    MatrixXd J=derivative(zero,Search),H=J.transpose()*J;
    require((J-derivative(zero,Shift)).norm()<1e-7,"tangent mismatch");
    EigenSchur B(z);
    vector<Vec> p(z.t.size());
    auto gather=[&](){
        VectorXd x(n);
        std::copy_n(B.g.data()+6,m,x.data());
        for(int j=0;j<int(p.size());j++)x.segment<3>(m+3*j)=col(p[j]);
        return x;
    };
    for(double mu:{.003,0.}){
        require(B.build(z,s,mu)&&B.factor(z,mu),"factorization failed");
        B.points(z,p);
        MatrixXd A=H;
        A.diagonal()+=mu*H.diagonal();
        VectorXd ref=A.llt().solve(-J.transpose()*residual(zero,Search));
        require((gather()-ref).norm()<1e-6,"dense step mismatch");
    }
    Corrector corr;
    for(int i=0;i<2;i++){
        State v=s;
        VectorXd d=gather();
        require(update(z,s,B.g,p,Shift,1.,v),"invalid corrected step");
        VectorXd grad=derivative(d,Shift).transpose()*residual(d,Shift);
        corr.run<true>(z,s,v,B,p);
        require((gather()-d+H.llt().solve(grad)).norm()<1e-6,"pullback mismatch");
    }
    std::cout<<"PASS: tangent, dense reference, damping, two reused solves\n";
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
