// Guarded, symmetric 3x3 inverse by LDL^T. D is the point normal block.
    static bool pointInverse(const M33& A,M33& B){
        const double a=A(0,0);
        if(!(a>0))return false;
        const double ia=1/a,x=A(1,0)*ia,y=A(2,0)*ia,b=A(1,1)-x*A(1,0);
        if(!(b>0))return false;
        const double ib=1/b,h=A(2,1)-x*A(2,0),z=h*ib;
        const double c=(A(2,2)-y*A(2,0))-z*h;
        if(!(c>0))return false;
        const double ic=1/c,t=x*z-y;
        B(0,0)=ia+x*x*ib+t*t*ic;
        B(1,0)=B(0,1)=-x*ib-t*z*ic;
        B(1,1)=ib+z*z*ic;
        B(2,0)=B(0,2)=t*ic;
        B(2,1)=B(1,2)=-z*ic;
        B(2,2)=ic;
        return true;
    }
    static inline void subOuter(M66& D,const M36& h,const M36& v){
#if defined(__AVX512F__)
        // D is column major; construct all six entries of h^T(:,r) at once.
        __m512d a[3];
        for(int r=0;r<3;++r)a[r]=_mm512_set_pd(0.,0.,h(r,5),h(r,4),h(r,3),h(r,2),h(r,1),h(r,0));
        #pragma GCC unroll 6
        for(int k=0;k<6;++k){
            double *d=D.data()+6*k;
            auto u=_mm512_maskz_loadu_pd(63,d);
            for(int r=0;r<3;++r)u=_mm512_fnmadd_pd(a[r],_mm512_set1_pd(v(r,k)),u);
            _mm512_mask_storeu_pd(d,63,u);
        }
#else
        D.noalias()-=h.transpose()*v;
#endif
    }
