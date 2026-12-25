CXX ?= g++
CXXFLAGS ?= -std=c++20 -O3 -march=native -ffp-contract=fast
EIGEN_INCLUDE ?= /usr/include/eigen3
CPPFLAGS += -I$(EIGEN_INCLUDE) -DEIGEN_DONT_PARALLELIZE -DNDEBUG
H := $(wildcard src/*.hpp src/*.inc previous/*/*.hpp)
B := build
.PHONY: all
all: $(B)/fit $(B)/single $(B)/finish $(B)/compare
$(B):
	mkdir -p $@
$(B)/single: single.cpp $(H) | $(B)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@
$(B)/finish: single.cpp $(H) | $(B)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -DLOCAL_POLISH $< -o $@
$(B)/fit: fit.cpp single.cpp $(H) | $(B)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@
$(B)/compare: compare.cpp single.cpp $(H) | $(B)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@
.PHONY: test
test: $(B)/test_eigen
	./$(B)/test_eigen
$(B)/test_eigen: test_eigen.cpp $(H) | $(B)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@

.PHONY: parallel
parallel: $(B)/osg
$(B)/osg: parallel/motion.cpp parallel/single.cpp parallel/stress.hpp $(wildcard parallel/src/* previous/*/*.hpp) | $(B)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -fopenmp $< -o $@
