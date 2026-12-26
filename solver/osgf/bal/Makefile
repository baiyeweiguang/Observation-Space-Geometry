EIGEN_INCLUDE ?= /usr/include/eigen3
CXXFLAGS ?= -O3 -ffp-contract=fast -march=native -std=c++20 -fopenmp -DNDEBUG -DEIGEN_DONT_PARALLELIZE
join: join.cpp bal.hpp parallel.hpp basis.hpp point_feedback.hpp ../control.hpp ../solution.hpp
	$(CXX) $(CXXFLAGS) -I$(EIGEN_INCLUDE) join.cpp -o join
