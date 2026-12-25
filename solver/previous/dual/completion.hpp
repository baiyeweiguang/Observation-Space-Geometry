#pragma once
#include <vector>
#include <cmath>
#include <stdexcept>
#include <algorithm>

namespace dualba {
// A symmetric positive matrix on one 11-dimensional block and p triples.
// Store A, C_i and D_i. The unstored cross blocks are C_i A^{-1} C_j^T.
// Only scalar gradients and successive displacements enter the update.
struct Completed {
    using V = std::vector<double>;
    static constexpr int r=11;
    int n=0;
    V core,off,diag;
    double L[r][r]{};
    void factor() {
        for(int i=0;i<r;i++)for(int j=0;j<=i;j++){
            double t=core[i*r+j];
            for(int k=0;k<j;k++)t-=L[i][k]*L[j][k];
            if(i==j){
                if(!(t>0))throw std::runtime_error("Completion lost a positive pivot");
                L[i][j]=std::sqrt(t);
            }else L[i][j]=t/L[j][j];
        }
    }
    void reset(const V& b) {
        n=int(b.size());core.assign(r*r,0);off.assign((n-r)*r,0);
        diag.assign((n-r)*3,0);
        for(int i=0;i<r;i++)core[i*r+i]=b[i];
        for(int i=r;i<n;i++)diag[(i-r)*3+(i-r)%3]=b[i];
        factor();
    }
    void apply(const V& v,V& out) const {
        double h[r]{};
        for(int i=r;i<n;++i)
            for(int j=0;j<r;j++)h[j]+=off[(i-r)*r+j]*v[i];
        for(int i=0;i<r;i++){
            out[i]=h[i];
            for(int j=0;j<r;j++)out[i]+=core[i*r+j]*v[j];
        }
        for(int g=r;g<n;g+=3) {
            double t[r];
            for(int j=0;j<r;j++){
                double a=h[j];
                for(int k=0;k<3;k++)a-=off[(g-r+k)*r+j]*v[g+k];
                for(int k=0;k<j;k++)a-=L[j][k]*t[k];
                t[j]=a/L[j][j];
            }
            for(int j=r-1;j>=0;j--){
                for(int k=j+1;k<r;k++)t[j]-=L[k][j]*t[k];
                t[j]/=L[j][j];
            }
            for(int i=g;i<g+3;i++) {
                double a=0;
                for(int k=0;k<3;k++)a+=diag[(i-r)*3+k]*v[g+k];
                for(int j=0;j<r;j++)a+=off[(i-r)*r+j]*(v[j]+t[j]);
                out[i]=a;
            }
        }
    }
    void update(const V& s,const V& by,double c,double sy) {
        for(int i=0;i<n;i++) {
            double u=c*s[i]-by[i]/sy,a=s[i]/sy;
            auto term=[&](int j){return u*s[j]-a*by[j];};
            if(i<r){
                for(int j=0;j<=i;j++)core[j*r+i]=(core[i*r+j]+=term(j));
            }else{
                int g=i-(i-r)%3;
                for(int j=0;j<r;j++)off[(i-r)*r+j]+=term(j);
                for(int j=g;j<=i;j++){
                    int ix=(i-r)*3+j-g,iy=(j-r)*3+i-g;
                    diag[iy]=(diag[ix]+=term(j));
                }
            }
        }
        factor();
    }
};
}
