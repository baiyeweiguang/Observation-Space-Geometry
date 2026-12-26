#pragma once
using D=MatrixXd;

// Block Cholesky whitening of the Schur system. The same matrix-vector
// kernel serves the iteration and the two true-residual checks.
struct LocalOps {
    const Graph& g;
    int n;
    V rhs;
    vector<M9> W,S;
    vector<V> work;
    explicit LocalOps(const Linear& l):g(l.z),n(g.n),rhs(9*n),W(n),
            S(l.H.size()),work(omp_get_max_threads(),V(9*n)){
        int bad=0;
        #pragma omp parallel for reduction(|:bad)
        for(int i=0;i<n;i++){
            LLT<M9> d(l.H[g.find(i,i)]);
            if(d.info()!=Success){bad=1;continue;}
            W[i]=d.matrixU().solve(M9::Identity());
            rhs.segment<9>(9*i).noalias()=W[i].transpose()*l.rhs.segment<9>(9*i);
        }
        if(bad)throw runtime_error("nonpositive camera diagonal");
        #pragma omp parallel for schedule(static)
        for(int k=0;k<int(S.size());k++){
            auto [i,j]=g.pairlist[k];
            if(i==j)S[k].setIdentity();
            else S[k].noalias()=W[i].transpose()*l.H[k]*W[j];
        }
    }
    void multiply(const vector<M9>& A,const V& v,V& out){
        out.resize(9*n);
        #pragma omp parallel
        {
            auto& y=work[omp_get_thread_num()];
            y.setZero();
            #pragma omp for schedule(static)
            for(int k=0;k<int(A.size());k++){
                auto [i,j]=g.pairlist[k];
                y.segment<9>(9*i).noalias()+=A[k]*v.segment<9>(9*j);
                if(i!=j)y.segment<9>(9*j).noalias()+=A[k].transpose()*v.segment<9>(9*i);
            }
            #pragma omp for schedule(static)
            for(int i=0;i<n;i++){
                auto block=out.segment<9>(9*i);
                block.setZero();
                for(int t=0;t<omp_get_num_threads();t++)block+=work[t].segment<9>(9*i);
            }
        }
    }
    V decode(const V& x)const{
        V y(x.size());
        for(int i=0;i<n;i++)y.segment<9>(9*i).noalias()=W[i]*x.segment<9>(9*i);
        return y;
    }
    void project(const V& b){
        for(int i=0;i<n;i++)rhs.segment<9>(9*i).noalias()=W[i].transpose()*b.segment<9>(9*i);
    }
};
