#pragma once
// Classical world-coordinate BA reference. This header is never linked by dual/solve.cpp.
#include "../dual/local.hpp"
namespace classical {
using namespace dualba;
struct Cam{
    Vec row[3]={{1,0,0},{0,1,0},{0,0,1}},center{};
    Vec project(Vec X) const{
        auto p=X-center;
        return {dot(row[0],p),dot(row[1],p),dot(row[2],p)};
    }
    void move(const double* x) {
        // A left Cayley increment with derivative [x]_cross at zero.
        Vec d={-.5*x[0],-.5*x[1],-.5*x[2]};
        Vec q[] = {turn(d,{1,0,0}),turn(d,{0,1,0}),turn(d,{0,0,1})};
        Vec out[3];
        for(int i=0;i<3;i++)out[i]=q[i].x*row[0]+q[i].y*row[1]+q[i].z*row[2];
        std::copy(out,out+3,row);
        center=center+Vec{x[3],x[4],x[5]};
    }
};
struct Point {int k;Vec X;Obs obs;};
// Schur complement of a single Euclidean 3D point. Use a 19th entry for J^T r.
struct Block {
    double q[3][19],H[3][3];
    void eliminate(double damping){
        for(int j=0;j<3;j++)H[j][j]+=damping*std::max(H[j][j],1e-14);
        for(int i=0;i<3;i++) {
            double c=H[i][i];
            for(int j=0;j<i;j++)c-=H[i][j]*H[i][j];
            if(!(c>0))throw std::runtime_error("point singularity");
            H[i][i]=std::sqrt(c);
            for(int j=i+1;j<3;j++){
                double v=H[j][i];
                for(int k=0;k<i;k++)v-=H[j][k]*H[i][k];
                H[j][i]=v/H[i][i];
            }
            for(int k=0;k<i;k++)for(int j=0;j<19;j++)q[i][j]-=H[i][k]*q[k][j];
            for(int j=0;j<19;j++)q[i][j]/=H[i][i];
        }
    }
    Vec back(const double* dc) const{
        double x[3];
        for(int i=2;i>=0;i--){
            double t=-q[i][18];
            for(int k=0;k<18;k++)t-=q[i][k]*dc[k];
            for(int k=i+1;k<3;k++)t-=H[k][i]*x[k];
            x[i]=t/H[i][i];
        }
        return {x[0],x[1],x[2]};
    }
};
// Lower triangle, 17 subdiagonals. A three-frame track induces a camera clique of size 3.
struct Band{
    using Row=array<double,18>;
    vector<Row> H;
    V g;
    explicit Band(int n):H(n),g(n){}
    bool cholesky() {
        int n=int(H.size());
        for(int i=0;i<n;i++) {
            for(int j=std::max(0,i-17);j<=i;j++){
                double t=H[i][i-j];
                for(int k=std::max(0,i-17);k<j;k++)t-=H[i][i-k]*H[j][j-k];
                if(j==i){
                    if(!(t>0))return false;
                    H[i][0]=std::sqrt(t);
                }else H[i][i-j]=t/H[j][0];
            }
            double s=-g[i];
            for(int d=1;d<=std::min(i,17);++d)s-=H[i][d]*g[i-d];
            g[i]=s/H[i][0];
        }
        for(int i=n-1;i>=0;i--){
            double s=g[i];
            for(int d=1;d<=std::min(n-1-i,17);++d)s-=H[i+d][d]*g[i+d];
            g[i]=s/H[i][0];
        }
        return true;
    }
};
using Input=vector<vector<Obs>>;
struct World{
    vector<Cam> c,next;
    vector<Point> p;
    vector<Vec> proposed;
    vector<Block> W;
    double cost,initial;
    int attempts=0,steps=0;
    explicit World(const Input& z):c(z.size()+2),next(c.size()){
        for(size_t i=0;i<c.size();i++)c[i].center={double(i),0,0};
        for(size_t i=0;i<z.size();i++)for(auto& y:z[i]){
            double h=std::max(.02,(y[0]-y[4])/2);
            p.push_back({int(i),c[i+1].center+(1/h)*Vec{y[2],y[3],1},y});
        }
        W.resize(p.size());proposed.resize(p.size());
        initial=cost=loss(false);
    }
    double loss(bool trial) const {
        double E=0;
        for(size_t j=0;j<p.size();j++){
            auto& t=p[j];
            for(int k=0;k<3;k++) {
                Vec v=(trial?next:c)[t.k+k].project(trial?proposed[j]:t.X);
                if(!(v.z>1e-10))return std::numeric_limits<double>::infinity();
                double a=v.x/v.z-t.obs[2*k],b=v.y/v.z-t.obs[2*k+1];
                E+=a*a+b*b;
            }
        }
        return E;
    }
    bool trial(double damping) {
        ++attempts;
        Band b(6*int(c.size()));
        V scales(b.H.size());
        for(size_t j=0;j<p.size();j++) {
            Block& M=W[j]; M=Block{};
            const auto& pt=p[j];
            int start=6*pt.k;
            for(int k=0;k<3;k++){
                const auto& cam=c[pt.k+k];
                Vec y=cam.project(pt.X);
                double u=y.x/y.z,v=y.y/y.z;
                for(int a=0;a<2;a++){
                    double r=(a?v:u)-pt.obs[2*k+a];
                    Vec d=(1/y.z)*(cam.row[a]-(a?v:u)*cam.row[2]);
                    double Jp[]={d.x,d.y,d.z};
                    double Jc[]={a?-(1+v*v):-u*v,a?u*v:1+u*u,a?u:-v,-d.x,-d.y,-d.z};
                    if(pt.k+k==0)std::fill(Jc,Jc+6,0);
                    if(pt.k+k==1)Jc[3]=0; // fix C_1.x=1, other components free
                    for(int l=0;l<3;l++){
                        M.q[l][18]+=Jp[l]*r;
                        for(int h=0;h<=l;h++)M.H[l][h]+=Jp[l]*Jp[h];
                        for(int h=0;h<6;h++)M.q[l][6*k+h]+=Jp[l]*Jc[h];
                    }
                    for(int l=0;l<6;l++){
                        int row=start+6*k+l;
                        b.g[row]+=Jc[l]*r;
                        scales[row]+=Jc[l]*Jc[l];
                        for(int h=0;h<=l;h++)b.H[row][l-h]+=Jc[l]*Jc[h];
                    }
                }
            }
            M.eliminate(damping);
            for(int i=0;i<18;i++){
                double a=M.q[0][i],d=M.q[1][i],e=M.q[2][i];
                b.g[start+i]-=a*M.q[0][18]+d*M.q[1][18]+e*M.q[2][18];
                for(int k=0;k<=i;k++)
                    b.H[start+i][i-k]-=a*M.q[0][k]+d*M.q[1][k]+e*M.q[2][k];
            }
        }
        for(size_t i=0;i<scales.size();i++)
            b.H[i][0]+=(i<6 || i==9)?1:damping*std::max(scales[i],1e-14);
        if(!b.cholesky())return false;
        next=c;
        for(size_t j=0;j<next.size();j++)next[j].move(&b.g[6*j]);
        for(size_t j=0;j<p.size();j++)proposed[j]=p[j].X+W[j].back(&b.g[6*p[j].k]);
        double f=loss(true);
        if(!(f<cost))return false;
        cost=f;c.swap(next);
        for(size_t j=0;j<p.size();j++)p[j].X=proposed[j];
        ++steps;
        return true;
    }
    void optimize(double target,int cap=150){
        double mu=0;
        while(attempts<cap && cost>target) {
            double before=cost;
            if(trial(mu)) {
                if((before-cost)<=2.e-13*before)break;
                mu=mu<1e-13?0:0.15*mu;
            }else{
                mu=mu==0?1e-9:mu*10;
                if(mu>1.e4)break;
            }
        }
    }
};
}
