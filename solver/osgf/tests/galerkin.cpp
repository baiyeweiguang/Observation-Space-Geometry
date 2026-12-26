// Galerkin checks on linear regression with no camera or landmark variables.
#include "../control.hpp"
#include <Eigen/Cholesky>
#include <iostream>
#include <random>
using V = osg::Vector;
using D = Eigen::MatrixXd;

static void require(bool ok) {
    if (!ok) throw std::runtime_error("Galerkin check failed");
}
int main() {
    std::mt19937_64 rng(20261227);
    std::normal_distribution<double> normal;
    auto draw = [&](int rows, int cols) {
        return D::NullaryExpr(rows, cols, [&]{return normal(rng);}).eval();
    };
    int early=0, solves=0;
    double worst=0., tail=0.;
    auto compare = [&](double a, double b) {
        double err=std::abs(a-b)/std::max({1.,std::abs(a),std::abs(b)});
        require(err<1e-10);
        worst=std::max(worst,err);
    };
    for (int n : {12,20,32,48}) {
        // Moving target y(t)=t*y. Use a dense inverse metric unrelated to J.
        D J=draw(3*n,n), A=J.transpose()*J, L=draw(n,n);
        D M=D::Identity(n,n)+L*L.transpose()/n;
        V target=draw(n,1), y=J*target+.1*draw(3*n,1);
        V f=J*(.4*target+.1*draw(n,1));
        V a=J.transpose()*(y-f), b=J.transpose()*y;
        auto phase=osg::phase(a.dot(M*a),a.dot(M*b),b.dot(M*b));
        V g=J.transpose()*(f-(1.-phase.tau)*y);
        V h=phase.alpha*phase.tau*b-g;
        require(phase.shift<0. && (h-a-phase.shift*b).norm()<1e-11*h.norm());
        auto apply=[&](const V& x,V& v){v.noalias()=A*x;};
        auto inv=[&](const V& r,V& v){v.noalias()=M*r;};
        V optimum=A.llt().solve(h);
        for (double tol : {.15, .005, 1e-8}) {
            int checks=0;
            auto verify=[&](const V& x){++checks;return x.dot(a)>0;};
            auto w=osg::solve(h,apply,inv,verify,tol);
            require(checks>0 && w.it>0 && w.gain>=w.last && w.last>0);
            V r=h-A*w.x, d=optimum-w.x;
            // Direct objective reduction and the missing energy at this iterate.
            compare(w.gain,2*h.dot(w.x)-w.x.dot(A*w.x));
            double drop=(y-f).squaredNorm()-(y-f-J*w.x).squaredNorm();
            double predicted=2*a.dot(w.x)-w.x.dot(A*w.x);
            require(osg::accept(drop,predicted));
            compare(drop,predicted);
            compare(w.gain+d.dot(A*d),h.dot(optimum));
            compare(w.tail,r.dot(M*r));
            double rel=std::sqrt(r.dot(M*r)/h.dot(M*h));
            require(rel<=tol*(1.+1e-7));
            tail=std::max(tail,rel/tol);
            early+=(w.it<n); ++solves;
            auto neg=osg::solve(-h,apply,inv,[](const V&){return true;},tol);
            require((w.x+neg.x).norm()<1e-11*w.x.norm());
            compare(w.gain,neg.gain);
        }
    }
    // Two modes: the final gain is exactly what the first direction misses.
    V h(2);h<<2.,1.;
    auto diag=[](const V& x,V& y){y<<x[0],2.*x[1];};
    auto identity=[](const V& x,V& y){y=x;};
    auto ok=[](const V&){return true;};
    auto z=osg::solve(h,diag,identity,ok,1e-8);
    require(z.it==2 && early>0);
    compare(z.gain,4.5);
    compare(z.last,4.5-25./6.);
    auto empty=osg::solve(V::Zero(2),diag,identity,ok,.01);
    require(empty.it==0 && empty.gain==0 && empty.tail==0 && empty.x.isZero());
    bool rejected=false;
    try { osg::solve(h,[](const V& x,V& y){y=-x;},identity,ok,.01); }
    catch (const std::runtime_error&) {rejected=true;}
    require(rejected);
    std::cout<<"Galerkin systems "<<solves<<" truncated "<<early
             <<" max_scaled_error "<<worst<<" max_residual_over_tolerance "<<tail<<"\nPASS\n";
}
