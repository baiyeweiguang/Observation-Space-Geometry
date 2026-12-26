#pragma once
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <iostream>
#include <fstream>
#include <stdexcept>
// Optional portable output for the verified state. Not on the solver clock.
// All counts are uint32. R is row-major and maps world offsets to camera rays.
namespace osg {
// A target, if supplied, affects only termination after an accepted state.
// No reference files are opened by the solvers. No goal is active by default.
inline double targetSSE(){
    const char* s=std::getenv("OSG_TARGET_SSE");
    if(!s || !*s)return -1.;
    char* e=nullptr;
    double x=std::strtod(s,&e);
    if(e==s || *e || !std::isfinite(x) || x<0)throw std::runtime_error("invalid target SSE");
    return x;
}
inline int finishTarget(double goal,double cost){
    if(goal>=0 && !(cost<=goal)){
        std::cerr<<"verified SSE exceeds target, returning the last accepted state\n";
        return 2;
    }
    return 0;
}
template<class CameraAt,class PointAt>
void saveSolution(std::uint32_t kind, std::uint32_t cameras, std::uint32_t points,
                  double baseline,double sse,CameraAt camera,PointAt point) {
    const char* path=std::getenv("OSG_SOLUTION");
    if(!path||!*path)return;
    if(std::endian::native!=std::endian::little || sizeof(double)!=8)
        throw std::runtime_error("solution export needs little-endian float64");
    std::ofstream f;
    f.exceptions(std::ios::badbit|std::ios::failbit);
    f.open(path,std::ios::binary|std::ios::out);
    auto write=[&](const auto& v){f.write(reinterpret_cast<const char*>(&v),sizeof(v));};
    f.write("OSGBA01",8);write(kind);write(cameras);write(points);write(baseline);write(sse);
    for(std::uint32_t i=0;i<cameras;i++)write(camera(i));
    for(std::uint32_t j=0;j<points;j++)write(point(j));
    f.close();
}
}
