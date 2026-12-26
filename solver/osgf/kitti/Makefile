CXXFLAGS ?= -O3 -march=native -ffp-contract=fast -std=c++20 -fopenmp -DNDEBUG -DEIGEN_DONT_PARALLELIZE
EIGEN_INCLUDE ?= /usr/include/eigen3
motion: $(wildcard src/* *.cpp *.hpp ../control.hpp ../solution.hpp)
	$(CXX) $(CXXFLAGS) -I$(EIGEN_INCLUDE) motion.cpp -o motion
