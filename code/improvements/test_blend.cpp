// g++ -std=c++17 -O2 test_blend.cpp -lgmpxx -lgmp -o test_blend
// Assertions must stay enabled.
#ifdef NDEBUG
#error Enable assertions to test the exact blend implementation
#endif
#define MODULAR_BLEND_CHECKS
#include "blend.hpp"
#include <iostream>
#include <random>

namespace {
using std::vector;
std::mt19937_64 rng(0x65140e);
int next_int(int n) { return int(rng() % unsigned(n)); }

void check_matrices(int count) {
    using namespace modular::blend_detail;
    for (int test = 0; test < count; ++test) {
        const int d = 1 + next_int(20), r = d + 1 + next_int(d);
        Matrix matrix(d, vector<Integer>(r));
        for (auto& row : matrix) for (auto& v : row) {
            switch (test%6) {
              case 0: v = 0; break;
              case 1: v = next_int(3) - 1; break;
              case 2: v = next_int(1000001) - 500000; break;
              default: v = next_int(31) - 15; break;
            }
        }
        if (d>=2 && test%4 == 0) matrix[1] = matrix[0];
        if (test%7 == 0) for (auto& row : matrix) {
            row[0] = row[1];
            if (r > 2) row[2] = -row[1];
        }
        Integer Q = 1 + next_int(100);
        vector<Integer> nums(r);
        for (auto& num : nums) num = next_int(1 + int(Q.get_si()));
        if (test%2 == 0) for (auto& num : nums) num = nums[0];
        compress(std::move(matrix), nums, Q);
        int frac = 0;
        for (const auto& num : nums) frac += num > 0 && num < Q;
        assert(frac <= d);
    }
    std::cout << count << " exact matrix reductions passed\n";
}

void check_case(const vector<int>& x, const vector<int>& indices, bool binary) {
    const int n = int(x.size());
    vector<int> owner = binary
        ? modular::blend_partial(x, indices, [](int a, int b) { return a ^ b; })
        : modular::blend_partial(x, indices);
    vector<int> pending(n), used(n), colors(n);
    for (int i : indices) pending[i] = 1, colors[x[i]] = 1;
    int missing = int(indices.size());
    for (int q = 0; q < n; ++q) if (owner[q] != -1) {
        int i = owner[q];
        assert(i>=0 && i<n && pending[i] == 1);
        pending[i] = 0;
        int p = binary ? q ^ x[i] : (q - x[i] + n) % n;
        assert(used[p]++ == 0);
        --missing;
    }
    int s = std::accumulate(colors.begin(), colors.end(), 0);
    int depth = 0;
    for (int m = n; m > 1; m = (m+1)/2) ++depth;
    int bound = 0;
    for (int d = s; d >= 2; d = (d+1)/2)
        bound += (d+1)*(depth+1);
    // L1 deviation controls the deficit by its negative half.
    assert(missing <= bound);
}

void check_lists(int rounds) {
    int count = 0;
    for (int n=1; n<=10; ++n) {
        vector<int> x(n), all(n);
        std::iota(all.begin(), all.end(), 0);
        auto go = [&](auto self, int i, int last) -> void {
            if (i==n) { check_case(x, all, false); ++count; return; }
            for (int v=last; v<n; ++v) {
                x[i] = v;
                self(self, i+1, v);
            }
        };
        go(go, 0, 0);
    }
    std::cout << count << " multisets through n=10 passed\n";
    for (int t = 0; t < rounds; ++t) {
        bool binary = t % 3 == 0;
        int n = binary ? 1 << next_int(12) : 1 + next_int(1200);
        int s = 1 + next_int(std::min(n, 12));
        vector<int> x(n), indices(n), support(s);
        for (int& v : support) v = next_int(n);
        for (int& v : x) v = support[next_int(s)];
        std::iota(indices.begin(), indices.end(), 0);
        std::shuffle(indices.begin(), indices.end(), rng);
        if (t % 2 == 0) indices.resize(next_int(n+1));
        check_case(x, indices, binary);
    }
    std::cout << rounds << " cyclic and binary group sublists passed\n";
    for (int n : {16384,100000}) {
        for (int s : {2,5,11,30}) {
            vector<int> indices(n), x(n), support(s);
            std::iota(indices.begin(), indices.end(), 0);
            for (int& v : support) v = next_int(n);
            for (int& v : x) v = support[next_int(s)];
            check_case(x, indices, n==16384);
        }
    }
    std::cout << "Large cases through n=100000 passed\n";
}
} // namespace

int main() {
    check_matrices(5000);
    check_lists(3000);
}
