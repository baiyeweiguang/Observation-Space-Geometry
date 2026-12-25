#pragma once
#include "solve.hpp"
namespace testba {
// Lower triangular storage. A local packet has 6 columns on the left and 5 on the right.
struct Packet {double g[11]{},a[11][11]{};};
template<int K> bool chol(double (&M)[K][K]){
    for(int i=0;i<K;i++){
        for(int j=0;j<=i;j++){
            double a=M[i][j];
            for(int k=0;k<j;k++)a-=M[i][k]*M[j][k];
            if(i==j){
                if(!(a>1.e-13))return false;
                M[i][j]=std::sqrt(a);
            }else M[i][j]=a/M[j][j];
        }
    }
    return true;
}
// Cheap rank-one candidate. The power method is used only to propose a direction.
// The two Loewner checks decide whether to use the candidate or retain the whole packet.
bool rankOne(Packet& S,double q){
    double A[6][6],B[5][5],C[5][6];
    for(int i=0;i<6;i++)for(int j=0;j<=i;j++)A[i][j]=S.a[i][j];
    for(int i=0;i<5;i++)for(int j=0;j<=i;j++)B[i][j]=S.a[i+6][j+6];
    if(!chol(A)||!chol(B))return false;
    for(int i=0;i<5;i++)for(int j=0;j<6;j++){
        double a=S.a[i+6][j];
        for(int k=0;k<j;k++)a-=C[i][k]*A[j][k];
        C[i][j]=a/A[j][j];
    }
    for(int i=0;i<5;i++)for(int j=0;j<6;j++){
        double a=C[i][j];
        for(int k=0;k<i;k++)a-=B[i][k]*C[k][j];
        C[i][j]=a/B[i][i];
    }
    double G[5][5]{};
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)
        for(int k=0;k<6;k++)G[i][j]+=C[i][k]*C[j][k];
    int pivot=0;
    for(int i=1;i<5;i++)if(G[i][i]>G[pivot][pivot])pivot=i;
    double u[5]{};u[pivot]=1.;
    for(int it=0;it<5;it++){
        double v[5]{},d=0;
        for(int i=0;i<5;i++){
            for(int j=0;j<5;j++)v[i]+=G[i][j]*u[j];
            d+=v[i]*v[i];
        }
        if(!(d>1e-24))return false;
        double r=1./std::sqrt(d);
        for(int i=0;i<5;i++)u[i]=v[i]*r;
    }
    // C_hat = u u^T C. For each sign test q^2 I - Z Z^T by a small Cholesky.
    // Z = sign*C + (q-sign)*C_hat.
    double gu[5]{},value=0;
    for(int i=0;i<5;i++){
        for(int j=0;j<5;j++)gu[i]+=G[i][j]*u[j];
        value+=u[i]*gu[i];
    }
    for(int sign:{-1,1}){
        double H[5][5],b=q-sign;
        for(int i=0;i<5;i++)for(int j=0;j<=i;j++)
            H[i][j]=(i==j?q*q:0.)-G[i][j]-b*sign*(gu[i]*u[j]+gu[j]*u[i])-b*b*value*u[i]*u[j];
        if(!chol(H))return false;
    }
    double l[5]{},v[6]{},w[6]{};
    for(int i=0;i<5;i++){
        for(int j=0;j<=i;j++)l[i]+=B[i][j]*u[j];
        for(int j=0;j<6;j++)v[j]+=C[i][j]*u[i];
    }
    for(int i=0;i<6;i++)for(int j=0;j<=i;j++)w[i]+=A[i][j]*v[j];
    for(int i=0;i<5;i++)for(int j=0;j<6;j++)S.a[i+6][j]=l[i]*w[j];
    return true;
}
struct Band11{
    int n;
    using Row=std::array<double,11>;
    vector<Row> a;
    explicit Band11(int N):n(N),a(n){}
    void clear(){std::fill(a.begin(),a.end(),Row{});}
    void add(const Packet& S,int o){
        for(int i=0;i<11;i++)for(int j=0;j<=i;j++)a[o+i][i-j]+=S.a[i][j];
    }
    bool decompose(){
        for(int i=0;i<n;i++){
            auto& b=a[i];
            for(int k=std::min(10,i);k>=0;k--){
                double v=b[k];
                for(int j=k+1;j<=std::min(10,i);j++)v-=b[j]*a[i-k][j-k];
                if(k)b[k]=v*a[i-k][0];
                else{
                    if(!(v>0))return false;
                    b[0]=1/std::sqrt(v);
                }
            }
        }
        return true;
    }
    void inv(V& r)const{
        for(int i=0;i<n;i++){
            double v=r[i];const Row& b=a[i];
            for(int j=1;j<=std::min(i,10);j++)v-=b[j]*r[i-j];
            r[i]=v*b[0];
        }
        for(int i=n-1;i>=0;i--){
            double v=r[i]*a[i][0];
            for(int j=1;j<=std::min(i,10);j++)r[i-j]-=a[i][j]*v;
            r[i]=v;
        }
    }
    void mul(const V& p,V& y)const{
        for(int i=0;i<n;i++){
            const auto& b=a[i];double v=b[0]*p[i];
            for(int j=1;j<=std::min(i,10);j++){
                v+=b[j]*p[i-j];
                y[i-j]+=b[j]*p[i];
            }
            y[i]=v;
        }
    }
};
struct Trace{
    int systems=0,accepted=0,tests=0,k=0,compressed=0,changed=0,restart=0;
    double init=0,final=0,ms=0,build=0,linear=0,guard=0;
};
bool pcg(const Band11& S,const Band11& M,const V& rhs,V& x,Trace& trace,double tol=1e-6){
    V r=rhs,z=r;
    M.inv(z);V p=z,y(z.size());
    double ini=dot(z,r),g=ini;
    std::fill(x.begin(),x.end(),0.);
    if(ini==0)return true;
    if(!(g>0))return false;
    for(int k=0;k<40;k++){
        trace.k++;S.mul(p,y);
        double d=dot(y,p);
        if(!(d>0))return false;
        double alpha=g/d;
        for(size_t i=0;i<r.size();i++){
            x[i]+=alpha*p[i];r[i]-=alpha*y[i];
        }
        z=r;M.inv(z);double f=dot(r,z);
        if(f>=0&&f<=ini*tol*tol)return true;
        double beta=f/g;g=f;
        for(size_t i=0;i<x.size();i++)p[i]=z[i]+beta*p[i];
    }
    return false;
}
}
