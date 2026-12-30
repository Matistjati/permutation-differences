// C++17. Input: test count, then n and n integers for each case.
// Default: print two permutations of 0..n-1. --chairs: Kattis Chair Game format.
// --random: use the simpler randomized algorithm instead of deterministic batches.
// --short: random order, testing both orientations before each insertion.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

namespace modular {
using std::vector;
using i64 = std::int64_t;

// Each assigned index i is a pair (p,q) with q-p = x[i] (mod n).
// Its source p is implicit in its destination q and its label x[i].
struct Matching {
    const vector<int>& x;
    int n;
    vector<int> owner; // index at destination q, or -1

    explicit Matching(const vector<int>& input)
        : x(input), n(int(x.size())), owner(n, -1) {}

    // Alternate predecessor lookups until one path terminates.
    bool first_is_shorter(int i, int s, int t) const {
        const int h = int((i64(s) + t + x[i]) % n);
        auto advance = [&](int& v) {
            int q = h - v;
            if (q < 0) q += n;
            if (owner[q] < 0) return false;
            v = q - x[owner[q]];
            if (v < 0) v += n;
            return true;
        };
        while (advance(s)) if (!advance(t)) return false;
        return true;
    }

    // s and t are distinct free sources. Reverse the path ending at s
    // in the graph p -> h-q and add the arc t -> s. Return the new hole.
    int insert(int i, int s, int t) {
        assert(s != t);
        const int h = int((i64(s) + t + x[i]) % n);
        for (;;) {
            int q = h - s;
            if (q < 0) q += n;
            i = std::exchange(owner[q], i);
            if (i == -1) return s;
            s = q - x[i];
            if (s < 0) s += n;
        }
    }

    void finish(int last) {
        *std::find(owner.begin(), owner.end(), -1) = last;
    }

    // The returned vector is the first permutation. The second is x-a.
    vector<int> first_permutation() const {
        vector<int> a(n);
        for (int q = 0; q < n; ++q) a[owner[q]] = q;
        return a;
    }
};

// Expected O(n^(3/2)) on every input, using independent uniform samples.
template<class Generator>
void randomized(Matching& match, Generator& rng, bool shorter = false) {
    vector<int> holes(match.n);
    std::iota(holes.begin(), holes.end(), 0);
    vector<int> order = holes;
    if (shorter) std::shuffle(order.begin(), order.end(), rng);
    for (int j = 0; j + 1 < match.n; ++j) {
        const int i = order[j];
        auto pick = [&]() {
            return std::uniform_int_distribution<int>(0, int(holes.size()) - 1)(rng);
        };
        std::swap(holes[pick()], holes.back());
        int t = holes.back();
        holes.pop_back();
        int& s = holes[pick()];
        if (shorter && !match.first_is_shorter(i, s, t)) std::swap(s, t);
        s = match.insert(i, s, t);
    }
    match.finish(order.back());
}

// Choose k consecutive entries with minimum span in a sorted list.
template<class Key>
vector<int> window(const vector<int>& sorted, int k, Key key) {
    int best = 0;
    auto span = [&](int i) { return key(sorted[i+k-1]) - key(sorted[i]); };
    for (int i = 1; i <= int(sorted.size()) - k; ++i)
        if (span(i) < span(best)) best = i;
    return {sorted.begin() + best, sorted.begin() + best + k};
}

// A block keeps at most k input occurrences and k free sources.
// After using a pair, ignore both of its sources until the next block.
struct Block {
    const vector<int>& x;
    vector<int> pool, tasks;
    vector<char> active;
    vector<int> pairs; // unordered pairs of distinct active holes by integer sum
    vector<i64> prefix;
    int left;

    Block(const vector<int>& input, const vector<int>& holes,
          const vector<int>& remaining, int k)
        : x(input),
          pool(window(holes, k, [](int p) { return p; })),
          tasks(window(remaining, k, [&](int i) { return x[i]; })),
          active(x.size()), pairs(2 * x.size()), prefix(pairs.size()+1), left(k) {
        for (int s : pool) {
            active[s] = true;
            for (int t : pool) {
                if (t == s) break;
                ++pairs[std::size_t(s)+t];
            }
        }
    }

    void discard(int s) {
        active[s] = false;
        --left;
        for (int t : pool) if (active[t]) --pairs[std::size_t(s)+t];
    }

    // Retain the heavier half of a power-of-two interval at each step.
    // Counts use ordinary integer sums. Only the path operation needs mod n.
    i64 choose_sum(const vector<char>& pending) {
        for (std::size_t j = 0; j < pairs.size(); ++j)
            prefix[j+1] = prefix[j] + pairs[j];
        auto below = [&](i64 bound) {
            i64 total = 0;
            for (int i : tasks) if (pending[i]) {
                auto pos = std::clamp<i64>(bound - x[i], 0, i64(pairs.size()));
                total += prefix[pos];
            }
            return total;
        };
        i64 lo = 2LL * pool.front() + x[tasks.front()];
        const i64 hi = 2LL * pool.back() + x[tasks.back()];
        i64 width = 1;
        while (width <= hi - lo) width *= 2;
        i64 low_count = 0, high_count = below(hi + 1);
        while (width > 1) {
            width /= 2;
            i64 mid_count = below(lo + width);
            if (mid_count - low_count >= high_count - mid_count) {
                high_count = mid_count;
            } else {
                lo += width;
                low_count = mid_count;
            }
        }
        assert(high_count > low_count);
        return lo;
    }

    // Greedily take a maximal collection of disjoint triples with one sum.
    // Their reflected paths are disjoint, including their end vertices.
    void batch(Matching& match, vector<char>& pending, vector<char>& free_source) {
        i64 h = choose_sum(pending);
        [[maybe_unused]] const int before = left;
        for (int i : tasks) if (pending[i]) {
            i64 w = h - x[i];
            if (w < 0 || w >= i64(pairs.size()) || !pairs[w]) continue;
            for (int s : pool) if (active[s]) {
                i64 t = w - s;
                if (t < 0 || t >= match.n || t == s || !active[t]) continue;
                assert(free_source[s] && free_source[t]);
                discard(s);
                discard(int(t));
                pending[i] = false;
                free_source[s] = free_source[t] = false;
                int u = match.insert(i, s, int(t));
                free_source[u] = true;
                break;
            }
        }
        assert(left < before);
    }
};

// Deterministic O(n^(3/2)) time and O(n) words.
void deterministic(Matching& match) {
    int n = match.n;
    const auto& x = match.x;
    vector<char> free_source(n, true), pending(n, true);
    vector<int> remaining(n), holes;
    std::iota(remaining.begin(), remaining.end(), 0);
    std::sort(remaining.begin(), remaining.end(),
              [&](int i, int j) { return x[i] < x[j]; });
    for (;;) {
        holes.clear();
        for (int p = 0; p < n; ++p) if (free_source[p]) holes.push_back(p);
        int m = int(remaining.size());
        assert(int(holes.size()) == m);
        if (i64(m)*m <= n || m <= 2) break;

        int root = 1;
        while (i64(root+1)*(root+1) <= m) ++root;
        int k = std::min(m, n / root);
        Block block(x, holes, remaining, k);
        while (block.left >= 2 && 2*block.left >= k)
            block.batch(match, pending, free_source);
        remaining.erase(std::remove_if(remaining.begin(), remaining.end(),
                        [&](int i) { return !pending[i]; }), remaining.end());
    }
    // At most sqrt(n) single insertions remain.
    while (remaining.size() > 1) {
        int t = holes.back();
        holes.pop_back();
        holes.back() = match.insert(remaining.back(), holes.back(), t);
        remaining.pop_back();
    }
    match.finish(remaining.front());
}

// Precondition: each input is already reduced to [0,n). Empty means infeasible.
vector<int> solve(const vector<int>& x, bool use_random = false, bool shorter = false) {
    assert(!x.empty());
    int n = int(x.size());
    if (std::accumulate(x.begin(), x.end(), i64(0)) % n) return {};
    Matching match(x);
    if (use_random || shorter) {
        static std::mt19937_64 rng(std::random_device{}());
        randomized(match, rng, shorter);
    } else {
        deterministic(match);
    }
    return match.first_permutation();
}
} // namespace modular

#ifndef MODULARGAME_NO_MAIN
int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool chairs = false, use_random = false, shorter = false;
    for (int j = 1; j < argc; ++j) {
        std::string flag(argv[j]);
        if (flag == "--chairs") chairs = true;
        else if (flag == "--random") use_random = true;
        else if (flag == "--short") shorter = true;
        else return 1;
    }
    int tests;
    if (!(std::cin >> tests) || tests < 0) return 1;
    while (tests--) {
        int n;
        if (!(std::cin >> n) || n < 1) return 1;
        std::vector<int> x(n);
        for (int& v : x) {
            modular::i64 z;
            if (!(std::cin >> z)) return 1;
            v = int(z % n);
            if (v < 0) v += n;
        }
        auto a = modular::solve(x, use_random, shorter);
        if (a.empty()) {
            std::cout << "NO\n";
            continue;
        }
        std::vector<int> b(n);
        for (int i = 0; i < n; ++i) {
            int d = x[i] - a[i];
            if (d < 0) d += n;
            if (chairs) b[d ? n-d : 0] = x[i] ? x[i] : n;
            else b[i] = d;
        }
        auto print = [&](const std::vector<int>& row) {
            for (int i = 0; i < n; ++i)
                std::cout << row[i] << (i+1 == n ? '\n' : ' ');
        };
        std::cout << "YES\n";
        if (!chairs) print(a);
        print(b);
    }
}
#endif
