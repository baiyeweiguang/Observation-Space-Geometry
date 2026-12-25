// Single graph-to-graph entry point. Benchmark binaries retain their original timers.
#define LOCAL_POLISH
#define DIAGNOSTIC
#include "single.cpp"
#include <memory>

int main(int argc,char **argv) try {
    if (argc!=4) {
        cerr<<"usage: fit INPUT.bin METHOD NEW_OUTPUT.bin\nmethods:";
        for(auto m:methodNames) cerr<<" "<<m;
        cerr<<"\n";
        return 2;
    }
    int mode=0;
    while (mode<int(size(methodNames)) && string(argv[2])!=methodNames[mode]) ++mode;
    if (mode==int(size(methodNames))) throw runtime_error("unrecognized method");
    Model z;
    State input,output;
    loadGraph(argv[1],z,input);
    const double initial=loss(z,input,false);
    if(!isfinite(initial)) throw runtime_error("invalid start");
    tick=now();
    auto fit=run(z,input,mode,output);
    const double finalLoss=loss(z,output,false);
    if(!isfinite(finalLoss)||finalLoss>initial||abs(finalLoss-fit.final)>1.e-10)
        throw runtime_error("final objective check failed");
    auto closeFile=[](FILE *p){fclose(p);};
    unique_ptr<FILE,decltype(closeFile)> f(fopen(argv[3],"wbx"),closeFile);
    if(!f) throw runtime_error("cannot create output, use a new file name");
    auto put=[&](const void *p,size_t bytes){
        if(fwrite(p,1,bytes,f.get())!=bytes) throw runtime_error("incomplete write");
    };
    int32_t hdr[]={int32_t(z.n),int32_t(z.t.size()),int32_t(z.marks)};
    put(hdr,12);put(&z.B,8);
    for(auto &c:output.c){for(auto &row:c.R)put(&row,24);put(&c.C,24);}
    for(auto &t:z.t){int32_t seg[]={int32_t(t.p),int32_t(t.b+1)};put(seg,8);}
    put(output.P.data(),24*output.P.size());
    for(auto &t:z.t)for(auto &obs:t.m)put(&obs.meas,24);
    if(fclose(f.release())) throw runtime_error("output close failed");
    cout<<setprecision(17)<<methodNames[mode]<<" initial "<<initial<<" final "<<finalLoss
        <<" systems "<<fit.systems<<" extra_rhs "<<fit.refresh<<endl;
} catch(const exception &e){cerr<<e.what()<<endl;return 1;}
