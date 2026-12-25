CXX ?= g++
CXXFLAGS ?= -std=c++20 -O3 -march=native -ffp-contract=fast
H := $(wildcard src/*.hpp src/*.inc previous/*/*.hpp)
B := build
.PHONY: all
all: $(B)/fit $(B)/single $(B)/finish
$(B):
	mkdir -p $@
$(B)/single: single.cpp $(H) | $(B)
	$(CXX) $(CXXFLAGS) $< -o $@
$(B)/finish: single.cpp $(H) | $(B)
	$(CXX) $(CXXFLAGS) -DLOCAL_POLISH $< -o $@
$(B)/fit: fit.cpp single.cpp $(H) | $(B)
	$(CXX) $(CXXFLAGS) $< -o $@
