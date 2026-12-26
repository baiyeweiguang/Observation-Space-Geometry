#pragma once
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <fstream>
#include <iomanip>
#include <malloc.h>
namespace stereo{
struct Stamp{timespec w,c;};
static inline Stamp now(){
    Stamp s;clock_gettime(CLOCK_MONOTONIC_RAW,&s.w);clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&s.c);return s;
}
double elapsed(timespec a,timespec b){return (b.tv_sec-a.tv_sec)+(b.tv_nsec-a.tv_nsec)*1.e-9;}
static Stamp tick;
}
#include "src/eigen_schur.hpp"
using namespace stereo;
using namespace std;
void loadGraph(const char* path,Model& model,State& s){
    static_assert(sizeof(Vec)==24);
    ifstream f(path,ios::binary);f.exceptions(ios::failbit|ios::badbit);
    auto read=[&](void* p,size_t bytes){f.read(static_cast<char*>(p),bytes);};
    int32_t hdr[3]{};read(hdr,sizeof(hdr));
    model.n=hdr[0];int m=hdr[1];int nobs=hdr[2];
    if(model.n<2||model.n>100000||m<1||m>8000000||nobs<=m||nobs>30000000)throw runtime_error("input range");
    read(&model.B,sizeof(double));
    s.c.resize(model.n);
    for(auto& a:s.c){for(auto& v:a.R)read(&v,24);read(&a.C,24);}
    vector<array<int32_t,2>> index(m);read(index.data(),8*size_t(m));
    s.P.resize(m);read(s.P.data(),24*size_t(m));model.t.resize(m);
    vector<Vec> y(nobs);read(y.data(),24*size_t(nobs));
    for(int j=0;j<m;++j){
        auto& t=model.t[j];
        int len=index[j][1];t.p=index[j][0];
        if(len<2||len>model.n||t.p<0||t.p>model.n-len||model.marks>nobs-len)
            throw runtime_error("invalid segment");
        t.k=t.p+len/2;t.b=len-1;model.span=max(model.span,len);t.m.resize(len);
        for(int i=0;i<len;++i)t.m[i]={t.p+i,y[model.marks++]};
    }
    if(model.marks!=nobs||!(model.B>0)||!s.local(model))throw runtime_error("invalid calibration or support");
    model.base=s.L[0];
}
