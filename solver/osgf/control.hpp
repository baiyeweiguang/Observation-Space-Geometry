#pragma once
#include <Eigen/Core>
#include <stdexcept>
// Shared path controller. The endpoint RHS is a, the velocity forcing is b.
// Gram entries must refer to the same fixed positive metric and local chart.
#include <algorithm>
#include <cmath>
#include <limits>
namespace osg {
struct Phase {
    double tau=0., alpha=1., shift=0., drift=0.;
    bool blind=false;
};
// Upper bound on the reduction of forward motion. Feedback always has unit gain.
inline constexpr double slowdown=0.25;
inline Phase phase(double aa, double ab, double bb, double cap=1.) {
    Phase z;
    if (!(aa>0) || !(bb>0) || !std::isfinite(aa) || !std::isfinite(bb)
        || !std::isfinite(ab) || !std::isfinite(cap)
        || bb <= 1e-24 * aa) {
        z.blind=true; z.drift=(aa>0 ? 1. : 0.);
        return z;
    }
    z.tau=std::clamp(ab/bb,0.,std::clamp(cap,0.,1.));
    const double defect=(aa-z.tau*ab)-z.tau*(ab-z.tau*bb);
    z.drift=std::sqrt(std::clamp(defect/aa,0.,1.));
    z.alpha=1.-slowdown*z.drift;
    z.shift=(z.alpha-1.)*z.tau;
    return z;
}
}

namespace osg {
// The same scalar laws are used by both adapters. Only a positive verified
// drop is committed. A rejected or poorly predicted move invalidates the chart.
inline double tolerance(const Phase& p){return .005*(1.+2.*p.drift);}
inline bool accept(double drop,double predicted){
    return std::isfinite(drop)&&drop>0.&&std::isfinite(predicted)&&predicted>0.;
}
inline bool refresh(double drop,double predicted){
    return !accept(drop,predicted) || std::abs(drop-predicted)>predicted/3.;
}
using Vector=Eigen::VectorXd;
struct Solution {
    Vector x;
    int it=0;
    double gain=0.,last=0.,tail=0.;
};

// Galerkin approximation of the velocity-plus-feedback right hand side.
// A and M are fixed SPD actions on the free space, and need not be formed.
// gain sums the reductions of q(x)=x'Ax-2h'x along conjugate directions.
// A tiny increment alone is insufficient: check the residual in M as well.
template<class MatrixAction,class InverseAction,class Check>
Solution solve(const Vector& h, MatrixAction&& A, InverseAction&& M,
               Check&& verify, double tol) {
    if(!(tol>0. && tol<1.) || !h.allFinite())throw std::invalid_argument("forcing");
    Solution w{Vector::Zero(h.size())};
    if(h.isZero(0.))return w;
    Vector r=h,z(h.size()),p(h.size()),v(h.size());
    M(r,z);
    const double initial=r.dot(z), eta=tol*tol;
    double rho=initial;
    p=z;
    for(int k=0;k<3000;++k){
        A(p,v);
        const double den=p.dot(v);
        if(!(den>0. && rho>0.)||!std::isfinite(den+rho))throw std::runtime_error("non-SPD action");
        const double step=rho/den;
        w.x+=step*p;
        r-=step*v;
        w.last=step*rho;
        w.gain+=w.last;
        ++w.it;
        M(r,z);
        double next=r.dot(z);
        if(!(next>=0.)||!std::isfinite(next))throw std::runtime_error("invalid dual metric");
        const bool small=w.last<=eta*w.gain;
        const bool exact=next<=64*std::numeric_limits<double>::epsilon()*initial;
        if((small && next<=eta*initial) || exact){
            A(w.x,v);v=h-v;
            Vector check(h.size());M(v,check);
            w.tail=v.dot(check);
            if(w.tail>=0. && w.tail<=eta*initial && verify(w.x))return w;
            // Restart only in the event of appreciable roundoff drift.
            if(exact || w.tail>4.*next){
                p=z=check;r=v;rho=w.tail;continue;
            }
        }
        p=z+(next/rho)*p;
        rho=next;
    }
    throw std::runtime_error("Galerkin iteration limit");
}
}
