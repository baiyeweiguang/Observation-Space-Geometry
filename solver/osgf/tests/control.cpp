#include "../control.hpp"
#include <random>
#include <iostream>
#include <stdexcept>
int main(){
  std::mt19937_64 gen(20261227);
  std::normal_distribution<double> normal;
  double worst=0., minCos=1.;
  for(int i=0;i<4000;i++){
    double a[20],b[20],m[20],u=0.,v=0.,w=0.;
    const double cap=(i%7)/6.;
    for(int j=0;j<20;j++){
      a[j]=normal(gen);b[j]=normal(gen)+(i%5)*a[j];
      if(i%11==0)b[j]=a[j];if(i%13==0)b[j]=0;
      m[j]=std::exp(normal(gen));
      u+=a[j]*m[j]*a[j];v+=a[j]*m[j]*b[j];w+=b[j]*m[j]*b[j];
    }
    auto f=osg::phase(u,v,w,cap);
    if(!(f.tau>=0.&&f.tau<=cap&&f.alpha>=0.75&&f.alpha<=1.))throw std::runtime_error("controller");
    double dot=0.,drift=0.;
    for(int j=0;j<20;j++){
      const double c=a[j]-f.tau*b[j];drift+=c*c*m[j];
      dot+=m[j]*a[j]*(a[j]+f.shift*b[j]);
    }
    worst=std::max(worst,std::abs(std::sqrt(drift/u)-f.drift));
    minCos=std::min(minCos,dot/u);
    if(!(dot+1e-12*u>=f.alpha*u && worst<=1e-7))throw std::runtime_error("descent bound");
  }
  std::cout<<"cases 4000 worst_drift_error "<<worst<<" min_slope_ratio "<<minCos<<"\n";
}
