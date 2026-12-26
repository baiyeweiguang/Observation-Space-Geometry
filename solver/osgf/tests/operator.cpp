// Non-camera nonlinear least squares. Only J^T J actions and a diagonal metric.
// No graph types, camera models, or storage from either BA adapter.
#include "../control.hpp"
#include <iostream>
#include <random>
using Eigen::MatrixXd;
using osg::Vector;
int check(bool bounded){
    constexpr int m=257,n=23;
    std::mt19937 gen(721);
    std::normal_distribution<double> normal(0.,1.);
    MatrixXd B(m,n);
    for(auto& e:B.reshaped())e=normal(gen)/std::sqrt(n);
    auto observe=[&](const Vector& x)->Vector{
        Vector t=B*x; if(bounded)return t.array().tanh().matrix();return (t.array()+t.array().cube()/3.).matrix();
    };
    Vector truth=Vector::LinSpaced(n,-.6,.9),target=observe(truth);
    Vector x=Vector::Zero(n),vel=target-observe(x);
    double cap=1.,cost=vel.squaredNorm(),initial=cost;int feedback=0,steps=0;
    for(;steps<30 && cost>initial*1.e-20;steps++){
        Vector res=target-observe(x);
        Vector t=B*x,deriv=Vector::Ones(m);
        if(bounded)deriv.array()-=t.array().tanh().square();
        else deriv.array()+=t.array().square();
        MatrixXd J=deriv.asDiagonal()*B;
        Vector a=J.transpose()*res,b=J.transpose()*vel;
        Vector D=J.colwise().squaredNorm().transpose().cwiseInverse();
        auto gram=[&](const Vector& q,const Vector& r){return q.dot(D.cwiseProduct(r));};
        auto ph=osg::phase(gram(a,a),gram(a,b),gram(b,b),cap);
        auto A=[&](const Vector& p,Vector& y){y=J.transpose()*(J*p);};
        auto M=[&](const Vector& r,Vector& y){y=D.cwiseProduct(r);};
        auto w=osg::solve(a+ph.shift*b,A,M,[](const Vector& v){return v.allFinite();},osg::tolerance(ph));
        double pred=2*a.dot(w.x)-(J*w.x).squaredNorm();
        Vector next=x+w.x;
        double value=(target-observe(next)).squaredNorm();
        if(!osg::accept(cost-value,pred))return 1;
        if(std::abs(ph.shift)>1.e-14)feedback++;
        bool refresh=osg::refresh(cost-value,pred);
        x=next;cost=value;cap=ph.tau;
        if(refresh){cap=1;vel=target-observe(x);}
    }
    double error=(x-truth).norm()/truth.norm();
    std::cout<<(bounded?"tanh":"cubic")<<" operator steps "<<steps<<" feedback "<<feedback<<" SSE_ratio "<<cost/initial<<" relative_error "<<error<<std::endl;
    return !((!bounded || feedback>0) && error<1.e-8);
}

int main(){return check(false)||check(true);}
