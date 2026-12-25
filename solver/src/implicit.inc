// Strong comparison for the identical partition. S = A - X C^-1 X^T,
// preconditioned by an exact banded factorization of A. The latter includes
// every long-track diagonal camera term and the exact short-track Schur matrix.
bool iterative(const Model& z,double mu,int& iters){
    for(int j=0;j<r;j+=3){
        // Invert each independent symmetric 3x3 block of C.
        double a=L(j)[j],b=L(j+1)[j],c=L(j+2)[j],d0=L(j+1)[j+1],e=L(j+2)[j+1],f=L(j+2)[j+2];
        double x=d0*f-e*e,y=c*e-b*f,z0=b*e-c*d0,t=a*x+b*y+c*z0;
        if(!(t>0))return false;
        double k=1/t;
        L(j)[j]=x*k;L(j+1)[j]=y*k;L(j+2)[j]=z0*k;
        L(j+1)[j+1]=(a*f-c*c)*k;L(j+2)[j+1]=(b*c-a*e)*k;L(j+2)[j+2]=(a*d0-b*b)*k;
    }
    auto Cinv=[&](V& v){
        for(int i=0;i<r;i+=3){
            double a=v[i],b=v[i+1],c=v[i+2];
            v[i]=L(i)[i]*a+L(i+1)[i]*b+L(i+2)[i]*c;
            v[i+1]=L(i+1)[i]*a+L(i+1)[i+1]*b+L(i+2)[i+1]*c;
            v[i+2]=L(i+2)[i]*a+L(i+2)[i+1]*b+L(i+2)[i+2]*c;
        }
    };
    V base=h,bet=ag,res=g,sol(n,0.),v(n),p(n),out(n),tmp(r);
    Cinv(bet);
    for(int i=0;i<n;i++){
        bool fixed=i<6||(z.mono()&&i==9+z.axis);
        base[tail[i]]+=fixed?1:mu*max(1.e-14,d[i]);
        double a=-res[i];
        for(int j=0;j<r;j++)a+=X(i)[j]*bet[j];
        res[i]=a;
    }
    if(!factorize<false>(z,mu))return false;
    auto prec=[&](const V& b,V& y){
        y=b;
        for(int i=n-1;i>=0;i--){
            auto a=row(i);int k=i-first[i];
            axpy(y.data()+first[i],a-k,k,y[i]);
            y[i]*=a[0];
        }
        for(int i=0;i<n;i++){
            double x=y[i];auto a=row(i);
            for(int j=first[i];j<i;j++)x-=a[j-i]*y[j];
            y[i]=x;
        }
    };
    auto mul=[&](const V& b,V& y){
        std::fill(tmp.begin(),tmp.end(),0.);
        for(int i=0;i<n;i++)axpy(tmp.data(),X(i),r,-b[i]);
        Cinv(tmp);
        for(int i=0;i<n;i++){
            auto a=base.data()+tail[i];double x=a[0]*b[i];
            for(int j=first[i];j<i;j++){x+=a[j-i]*b[j];y[j]+=a[j-i]*b[i];}
            for(int j=0;j<r;j++)x-=X(i)[j]*tmp[j];
            y[i]=x;
        }
    };
    prec(res,v);p=v;
    double start=dot(res,v),energy=start;
    if(!(start>=0))return false;
    int cap=std::max(50,std::min(2000,6*r+40));
    for(int i=0;energy>1.e-16*start;i++){
        if(i>=cap||!(energy>0))return false;
        iters++;
        mul(p,out);
        double d0=dot(p,out);
        if(!(d0>0))return false;
        double alpha=energy/d0;
        for(int j=0;j<n;j++){sol[j]+=alpha*p[j];res[j]-=alpha*out[j];}
        prec(res,v);double q=dot(res,v);
        if(!(q>=0))return false;
        double beta=q/energy;energy=q;
        for(int j=0;j<n;j++)p[j]=v[j]+beta*p[j];
    }
    g=sol;
    for(int i=0;i<n;i++)axpy(ag.data(),X(i),r,-g[i]);
    Cinv(ag);for(double& x:ag)x=-x;
    return true;
}
