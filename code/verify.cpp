// Build separately with g++ -O2 -std=c++17 verify.cpp -o verify
// Assertions must stay enabled.
#ifdef NDEBUG
#error Enable assertions to run the checks
#endif
#define MODULAR_FREQUENT_NO_MAIN
#include "frequent.cpp"
#include <set>

namespace {
using std::vector;
std::mt19937_64 rng(53673274);
long long tests = 0;
std::mt19937_64 hierarchy_rng(20261229);
modular::frequent_detail::Stats counters;
long long audited = 0;

void check(const vector<int>& x, bool feasible) {
    ++tests;
    const int n = int(x.size());
    for (int mode = 0; mode < 4; ++mode) {
        vector<int> a;
        if (mode == 3) {
            modular::frequent_detail::Stats sample;
            if (n <= 256) {
                a = modular::solve_frequent<true>(x, hierarchy_rng, sample);
                audited += feasible;
            } else {
                a = modular::solve_frequent(x, hierarchy_rng, sample);
            }
            counters.trials += sample.trials;
            counters.cycles += sample.cycles;
            counters.cuts += sample.cuts;
            counters.split += sample.split;
            counters.opened += sample.opened;
        } else if (mode && feasible) {
            modular::Matching match(x);
            modular::randomized(match, rng, mode == 2);
            a = match.first_permutation();
        } else {
            a = modular::solve(x, mode != 0, mode == 2);
        }
        assert(int(a.size()) == (feasible ? n : 0));
        if (!feasible) continue;
        vector<int> seen_a(n), seen_b(n), arrivals(n);
        for (int i = 0; i < n; ++i) {
            int b = (x[i] + n - a[i]) % n;
            assert(0 <= a[i] && a[i] < n && 0 <= b && b < n);
            assert((a[i] + b) % n == x[i]);
            assert(++seen_a[a[i]] == 1 && ++seen_b[b] == 1);
            int p = (n - b) % n;
            assert(++arrivals[(p + x[i]) % n] == 1);
        }
    }
}

void check_sum(const vector<int>& x) {
    check(x, std::accumulate(x.begin(), x.end(), 0LL) % int(x.size()) == 0);
}

// Test the decision against actual permutations, without using the sum test.
// Relabel the sources in increasing order and enumerate all destinations.
void exhaustive(int n) {
    vector<int> x(n), p(n);
    std::iota(p.begin(), p.end(), 0);
    std::set<vector<int>> possible;
    do {
        for (int i = 0; i < n; ++i) x[i] = (p[i] - i + n) % n;
        std::sort(x.begin(), x.end());
        possible.insert(x);
    } while (std::next_permutation(p.begin(), p.end()));

    int count = 1;
    for (int i = 0; i < n; ++i) count *= n;
    for (int code = 0; code < count; ++code) {
        int value = code;
        for (int& v : x) { v = value % n; value /= n; }
        auto sorted = x;
        std::sort(sorted.begin(), sorted.end());
        check(x, possible.count(sorted) != 0);
    }
}

void multisets(vector<int>& x, int i = 0, int low = 0) {
    if (i == int(x.size())) { check_sum(x); return; }
    for (int v = low; v < int(x.size()); ++v) {
        x[i] = v;
        multisets(x, i+1, v);
    }
}

void stress(int n, int rounds) {
    vector<int> x(n);
    for (int test = 0; test < rounds; ++test) {
        for (int i = 0; i < n; ++i) {
            switch (test) {
                case 0: x[i] = n-1; break;
                case 1: x[i] = i; break;
                case 2: x[i] = (i % 2) * (n/2); break;
                case 3: x[i] = int(rng() % (n/30+1)); break;
                case 4: x[i] = int((1LL*i*i) % n); break;
                default: x[i] = int(rng() % n); break;
            }
        }
        if (test % 13 != 9) {
            auto sum = std::accumulate(x.begin(), x.end()-1, 0LL);
            x.back() = int((n - sum%n) % n);
        }
        if (test % 6 == 1) std::sort(x.begin(), x.end());
        if (test % 6 == 2) std::sort(x.rbegin(), x.rend());
        if (test % 6 == 3) std::shuffle(x.begin(), x.end(), rng);
        check_sum(x);
    }
}
} // namespace

int main() {
    for (int n = 1; n <= 7; ++n) exhaustive(n);
    std::cout << tests << " ordered lists through n=7 passed brute force\n";
    tests = 0;
    for (int n = 8; n <= 12; ++n) {
        vector<int> x(n);
        multisets(x);
    }
    std::cout << tests << " multisets for n=8..12 passed\n";
    tests = 0;
    for (int n = 1; n <= 2400; n += 1+n/27) stress(n, 80);
    for (int n : {4096, 12347, 32768, 100000}) stress(n, 6);
    std::cout << tests << " structured and random cases through n=100000 passed\n";
    assert(counters.split && counters.cuts && counters.opened && counters.cycles);
    std::cout << "Frequent solver " << audited << " internal audits, "
              << counters.trials << " trials, " << counters.cycles << " cycle sets, "
              << counters.split << " with degree two, " << counters.cuts << " cuts, "
              << counters.opened << " opened segments\n";
}
