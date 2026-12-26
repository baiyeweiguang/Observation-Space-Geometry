#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <stdexcept>
#include <limits>
#include <vector>
namespace stereo_math {
using std::array;
using std::vector;
using V=vector<double>;
struct Vec { double x,y,z; };
inline Vec operator+(Vec a,Vec b) {return {a.x+b.x,a.y+b.y,a.z+b.z};}
inline Vec operator-(Vec a,Vec b) {return {a.x-b.x,a.y-b.y,a.z-b.z};}
inline Vec operator*(double s,Vec a) {return {s*a.x,s*a.y,s*a.z};}
inline double dot(Vec a,Vec b){return a.x*b.x+a.y*b.y+a.z*b.z;}
inline Vec cross(Vec a,Vec b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
inline Vec turn(Vec a,Vec u) {
    double w=dot(a,a);
    return (1/(1+w))*((1-w)*u+2*dot(a,u)*a+2*cross(a,u));
}
}
