CXX ?= g++
CXXFLAGS ?= -std=c++17 -O3 -Wall -Wextra
GMP = -lgmpxx -lgmp
BUILD ?= build
BIN = $(BUILD)/modulargame $(BUILD)/fast $(BUILD)/frequent
TEST = $(BUILD)/verify $(BUILD)/verify_fast $(BUILD)/test_blend $(BUILD)/check_path

.PHONY: all tests check
all: $(BIN)
tests: $(TEST)

$(BUILD):
	mkdir -p "$@"

$(BUILD)/modulargame: modulargame.cpp | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@

$(BUILD)/fast: fast.cpp fast.hpp improvements/blend.hpp | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@ $(GMP)

$(BUILD)/frequent: frequent.cpp frequent.hpp modulargame.cpp | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@

$(BUILD)/verify: verify.cpp frequent.cpp frequent.hpp modulargame.cpp | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@

$(BUILD)/verify_fast: verify_fast.cpp fast.hpp improvements/blend.hpp | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@ $(GMP)

$(BUILD)/test_blend: improvements/test_blend.cpp improvements/blend.hpp | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@ $(GMP)

$(BUILD)/check_path: lower/check_path.cpp | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@

check: all tests
	$(BUILD)/verify
	$(BUILD)/verify_fast
	$(BUILD)/test_blend
	python3 -B tests/check_cli.py "$(BUILD)"
	python3 -B tests/check_reflections.py
	python3 -B lower/check.py
	python3 -B lower/check_eviction.py
	python3 -B lower/check_ordered_binary.py
	$(BUILD)/check_path
	python3 -B lower/check_path_exact.py
	python3 -B lower/check_path_binary.py
	python3 -B lower/check_short_pairs.py
	python3 -B lower/check_adaptive.py
	python3 -B lower/check_advice.py
	python3 -B lower/check_template.py
	python3 -B lower/check_template_sampling.py
	python3 -B lower/check_bounds.py
