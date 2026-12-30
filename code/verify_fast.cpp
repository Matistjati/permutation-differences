// Verification of fast.hpp. Compile with assertions enabled and GMP.
#ifdef NDEBUG
#error Enable assertions to run the checks
#endif
#define MODULAR_BLEND_CHECKS
#define MODULAR_FAST_CHECKS
#include "fast.hpp"
#include <iostream>
#include <random>
#include <set>
#include <string>

namespace {
using namespace modular::fast_detail;
std::mt19937_64 rng(2026122901ULL);
long long tests = 0, feasible = 0;
Stats total;
int largest = 0;
int draw(int n) { return int(rng() % n); }
void balance(Ints& x) {
    const int n = int(x.size());
    auto sum = std::accumulate(x.begin(), x.end()-1, std::int64_t(0));
    x.back() = int((n - sum%n) % n);
}

void products() {
    // Includes non-powers of two, signed-domain reversal, limb boundaries,
    // a final zero coefficient and wide coefficients needing >64 product bits.
    for (int test = 0; test < 300; ++test) {
        int n = 1 + draw(400);
        Counts a(n), b(n);
        int k = test % 57;
        std::uint64_t mask = (std::uint64_t(1) << k) - 1;
        for (auto& v : a) v = rng() & mask;
        for (auto& v : b) v = rng() & mask;
        if (test % 3 == 0) a.back() = 0;
        if (test % 5 == 0) std::fill_n(b.begin(), 3*n/4, 0);
        auto ab = product(a, b), aa = product(a, a), ba = product(b, negate_domain(a));
        Counts c(n), d(n), e(n);
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
            c[(i+j)%n] += a[i] * b[j];
            d[(i+j)%n] += a[i] * a[j];
            e[(i-j+n)%n] += b[i] * a[j];
        }
        assert(ab == c && aa == d && ba == e);
    }
    std::cout << "900 exact cyclic products passed" << std::endl;
}

void check(const Ints& x, bool expected, bool quick = false) {
    ++tests;
    const int n = int(x.size());
    largest = std::max(largest, n);
    Stats s;
    auto a = modular::solve_fast(x, quick, &s);
    assert(!a.empty() == expected);
    if (!expected) return;
    ++feasible;
    assert(int(a.size()) == n);
    Ints b(n);
    for (int i = 0; i < n; ++i) {
        assert(0 <= a[i] && a[i] < n);
        b[i] = (x[i] + n - a[i]) % n;
        assert((a[i] + b[i]) % n == x[i]);
    }
    std::sort(a.begin(), a.end());
    std::sort(b.begin(), b.end());
    for (int i = 0; i < n; ++i) assert(a[i] == i && b[i] == i);
    total.dense += s.dense;
    total.endgame += s.endgame;
    total.blend += s.blend;
    total.repairs += s.repairs;
    total.rounds += s.rounds;
    total.chunks += s.chunks;
    total.sparse += s.sparse;
    total.flips += s.flips;
    total.path_steps += s.path_steps;
}

void ordered(int n) {
    // Exhaustive realizability by all permutations of destinations
    // with sources in increasing order. Index order can be restored freely.
    Ints x(n), q(n);
    std::iota(q.begin(), q.end(), 0);
    std::set<Ints> allowed;
    do {
        for (int i = 0; i < n; ++i) x[i] = (q[i]-i+n)%n;
        std::sort(x.begin(), x.end());
        allowed.insert(x);
    } while (std::next_permutation(q.begin(), q.end()));
    int count = 1;
    for (int i = 0; i < n; ++i) count *= n;
    for (int j = 0; j < count; ++j) {
        int u = j;
        for (int& v : x) { v = u%n; u /= n; }
        auto sorted = x;
        std::sort(sorted.begin(), sorted.end());
        check(x, allowed.count(sorted) == 1);
    }
}

void multisets(Ints& x, int i = 0, int lo = 0) {
    const int n = int(x.size());
    if (i == n) {
        check(x, std::accumulate(x.begin(), x.end(), 0) % n == 0);
        return;
    }
    for (int v = lo; v < n; ++v) {
        x[i] = v;
        multisets(x, i+1, v);
    }
}

void stress(int n, int which) {
    const int L = cube_root(n);
    Ints x(n);
    for (int i = 0; i < n; ++i) {
        switch (which) {
        case 0: x[i] = draw(n); break;
        case 1: x[i] = n-1; break;
        case 2: x[i] = i%2 ? n/2 : 0; break;
        case 3: x[i] = i; break;
        case 4: x[i] = (n-1) - draw(std::max(1, L-1)); break;
        case 5: x[i] = i%L; break;
        case 6: x[i] = i < L*L/2 ? i : 0; break;
        case 7: x[i] = int((std::int64_t(i)*i)%n); break;
        case 8: x[i] = draw(n/L)*L; break;
        case 9: x[i] = int((std::int64_t(i%L) * (n/L))%n); break;
        case 10: x[i] = (i < L*L ? draw(L+1) : 1)%n; break;
        default: x[i] = i < n/2 ? draw(n) : n-1;
        }
    }
    balance(x);
    if (which%3 == 1) std::sort(x.begin(), x.end());
    if (which%3 == 2) std::shuffle(x.begin(), x.end(), rng);
    check(x, true);
    if (n <= 2048) check(x, true, true);
    if (n > 1) {
        x[0] = (x[0] + 1)%n;
        check(x, false);
    }
}

void report(const std::string& kind) {
    std::cout << tests << " " << kind << " through n=" << largest << " (" << feasible
              << " feasible) passed" << std::endl;
    tests = feasible = largest = 0;
}
} // namespace

int main(int argc, char** argv) {
    bool smoke = argc == 2 && std::string(argv[1]) == "--smoke";
    products();
    for (int n = 1; n <= (smoke ? 5 : 7); ++n) ordered(n);
    report("ordered lists checked by permutation enumeration");
    for (int n = 8; n <= (smoke ? 9 : 12); ++n) {
        Ints x(n);
        multisets(x);
    }
    report("multisets checked against the sum criterion");
    for (int n : {8, 24, 26, 27, 35, 63, 64, 81, 124, 125, 215, 216, 217,
                  249, 256, 317, 343, 511, 512, 729, 997, 1000, 1301}) {
        if (smoke && n != 27 && n != 216 && n != 317) continue;
        for (int j = 0; j < 12; ++j) stress(n, j);
    }
    if (!smoke) {
        for (int n : {2511, 4096}) for (int j : {0, 4, 6, 8, 9}) stress(n, j);
        stress(10007, 0);
    }
    report("structured and random cases");
    assert(total.dense && total.endgame && total.blend && total.repairs);
    assert(total.rounds && total.chunks && total.sparse && total.flips);
    std::cout << "Dense batches " << total.dense << " + " << total.endgame
              << ", small-support calls " << total.blend << ", repairs " << total.repairs
              << ", sparse rounds " << total.rounds << ", batches " << total.sparse
              << ", chunks " << total.chunks << ", flips " << total.flips
              << ", path steps " << total.path_steps << std::endl;
}

