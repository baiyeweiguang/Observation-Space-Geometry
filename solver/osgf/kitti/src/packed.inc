// The three rows of H_pc live in registers. Six lanes store the camera DOFs,
// two padding lanes are never read from or written to the Schur envelope.
#if defined(__AVX512F__) && defined(__GNUC__) && !defined(OSG_UNPACKED)
    struct alignas(64) Rows6 { __m512d r[3]; };
    static inline __m512d packedRow(double u,double v,double w,Vec t) {
        return _mm512_set_pd(0.,0.,t.z,t.y,t.x,w,v,u);
    }
    static inline __m512d mixRows(const Rows6& h,double a,double b,double c) {
        return h.r[0]*a + h.r[1]*b + h.r[2]*c;
    }
    template<class Acc>
    bool packedEdge(const Model& z,const State& s,const Slice q,Acc& a) {
        vector<Rows6> data(z.span);
        Rows6* __restrict h=data.data();
        for(size_t j=q.a;j<q.b;++j){
            const auto& t=z.t[j];
            M33 D=M33::Zero(); E3 u=E3::Zero();
            for(int k=0;k<=t.b;++k){
                const int f=t.p+k;
                const auto& c=s.c[f];
                const Vec xyz=applyR(c.R,s.P[j]-c.C),obs=t.m[k].meas;
                const double iz=1./xyz.z, x=xyz.x*iz,y=xyz.y*iz,r=(xyz.x-z.B)*iz;
                const Vec cx=iz*(x*c.R[2]-c.R[0]),cy=iz*(y*c.R[2]-c.R[1]),cr=iz*(r*c.R[2]-c.R[0]);
                const Rows6 J{{packedRow(-x*y, 1+x*x, -y, cx),
                               packedRow(-1-y*y, x*y, x, cy),
                               packedRow(-r*y, 1+r*x, -y, cr)}};
                const __m512d v=mixRows(J,x-obs.x,y-obs.y,r-obs.z);
                auto g=a.g[f-q.lo].data();
                _mm512_mask_storeu_pd(g,63,_mm512_maskz_loadu_pd(63,g)+v);
                u[0]-=v[3];u[1]-=v[4];u[2]-=v[5];
                h[k].r[0]=mixRows(J,-cx.x,-cy.x,-cr.x);
                h[k].r[1]=mixRows(J,-cx.y,-cy.y,-cr.y);
                h[k].r[2]=mixRows(J,-cx.z,-cy.z,-cr.z);
                // pointInverse only reads the lower triangle.
                D(0,0)-=h[k].r[0][3];
                D(1,0)-=h[k].r[1][3];D(1,1)-=h[k].r[1][4];
                D(2,0)-=h[k].r[2][3];D(2,1)-=h[k].r[2][4];D(2,2)-=h[k].r[2][5];
            }
            auto& G=inverseD[j];
            if(!pointInverse(D,G))return false;
            rhsP[j].noalias()=G*u;
            a.gain+=u.dot(rhsP[j]);
            auto& b=rhsP[j];
            for(int k=0;k<=t.b;++k){
                auto g=a.g[t.p+k-q.lo].data();
                _mm512_mask_storeu_pd(g,63,_mm512_maskz_loadu_pd(63,g)-mixRows(h[k],b[0],b[1],b[2]));
                if(k==t.b)break;
                Rows6 v;
                for(int l=0;l<3;++l)v.r[l]=mixRows(h[k],G(l,0),G(l,1),G(l,2));
                auto dst=a.b.data()+offset[t.p+k]-offset[q.lo];
                for(int i=k+1;i<=t.b;++i){
                    auto d=dst[i-k].data();
                    #pragma GCC unroll 6
                    for(int l=0;l<6;l++){
                        auto acc=_mm512_maskz_loadu_pd(63,d+6*l);
                        acc=_mm512_fnmadd_pd(h[i].r[0],_mm512_set1_pd(v.r[0][l]),acc);
                        acc=_mm512_fnmadd_pd(h[i].r[1],_mm512_set1_pd(v.r[1][l]),acc);
                        acc=_mm512_fnmadd_pd(h[i].r[2],_mm512_set1_pd(v.r[2][l]),acc);
                        _mm512_mask_storeu_pd(d+6*l,63,acc);
                    }
                }
            }
        }
        return true;
    }
#endif
