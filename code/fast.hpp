#ifndef MODULAR_GAME_FAST_HPP
#define MODULAR_GAME_FAST_HPP

// Reference implementation of the deterministic cyclic algorithm in paper.tex.
// Compile with g++ -O3 -std=c++17 fast.cpp -lgmpxx -lgmp.
// Define MODULAR_FAST_CHECKS to verify invariants after every batch.
#include "improvements/blend.hpp"
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace modular {
namespace fast_detail {
using std::vector;
using Ints = vector<int>;
using Flags = vector<unsigned char>;
using Count = __uint128_t;
using Counts = vector<Count>;

constexpr int max_n = std::numeric_limits<int>::max() / 4;

inline int ceil_div(int a, int b) {
    return a / b + int(a % b != 0);
}
inline Count ceil_ratio(Count a, Count b) {
    return a / b + Count(a % b != 0);
}
inline int cube_root(int n) {
    int k = 1;
    while (std::int64_t(k + 1) * (k + 1) * (k + 1) <= n) ++k;
    return k;
}

// Exact nonnegative convolution. For a coefficient of a*b both
// ||a||_1 max(b) and ||b||_1 max(a) are bounds. Use the smaller one.
// With n < 2^29 the largest table below, R*Phi, has sum at most 2n^(10/3).
// Pack low-degree coefficients first, with a whole number of bytes each.
inline Counts linear_product(const Counts& a, const Counts& b) {
    assert(!a.empty() && !b.empty());
    const int na = int(a.size()), nb = int(b.size());
    Count sa = 0, sb = 0, ma = 0, mb = 0;
    int ca = 0, cb = 0;
    for (auto v : a) { sa += v; ma = std::max(ma, v); ca += (v != 0); }
    for (auto v : b) { sb += v; mb = std::max(mb, v); cb += (v != 0); }
    Counts out(na + nb - 1);
    if (!ca || !cb) return out;
    if (std::int64_t(ca) * cb <= 10LL * (na + nb)) {
        Ints nz;
        for (int j = 0; j < nb; ++j) if (b[j]) nz.push_back(j);
        for (int i = 0; i < na; ++i) if (a[i])
            for (int j : nz) out[i + j] += a[i] * b[j];
        return out;
    }
    int bytes = 0;
    for (Count bound = std::min(sa * mb, sb * ma); bound; bound >>= 8) ++bytes;
    assert(1 <= bytes && bytes <= 16);
    vector<unsigned char> packed(out.size() * bytes);
    auto pack = [&](mpz_class& dest, const Counts& src) {
        auto z = packed.begin();
        for (Count v : src) {
            for (int d = 0; d < bytes; ++d, v >>= 8) *z++ = static_cast<unsigned char>(v);
            assert(v == 0);
        }
        mpz_import(dest.get_mpz_t(), src.size(), -1, bytes, -1, 0, packed.data());
    };
    mpz_class A, B;
    pack(A, a);
    if (&a == &b) A *= A;
    else { pack(B, b); A *= B; }
    assert(mpz_sizeinbase(A.get_mpz_t(), 2) <= 8 * packed.size());
    std::size_t written = 0;
    mpz_export(packed.data(), &written, -1, bytes, -1, 0, A.get_mpz_t());
    for (std::size_t i = 0; i < written; ++i) {
        Count v = 0;
        for (int j = bytes - 1; j >= 0; --j) v = (v << 8) | packed[bytes * i + j];
        out[i] = v;
    }
    return out;
}
inline Counts product(const Counts& a, const Counts& b) {
    assert(a.size() == b.size());
    auto c = linear_product(a, b);
    const int n = int(a.size());
    for (int i = n; i < int(c.size()); ++i) c[i - n] += c[i];
    c.resize(n);
    return c;
}
inline Counts negate_domain(const Counts& a) {
    auto z = a;
    std::reverse(z.begin() + 1, z.end());
    return z;
}
inline Count energy(const Counts& a) {
    Count e = 0;
    for (auto v : a) e += v * v;
    return e;
}


struct Fenwick {
    Ints a;
    explicit Fenwick(int n) : a(n + 1) {}
    void mark(int i) {
        for (++i; i < int(a.size()); i += i & -i) ++a[i];
    }
    int prefix(int end) const {
        int count = 0;
        for (int i = end; i > 0; i -= i & -i) count += a[i];
        return count;
    }
    int interval(int lo, int hi) const { // inclusive, cyclic
        return prefix(hi + 1) - prefix(lo) + (lo <= hi ? 0 : prefix(int(a.size()) - 1));
    }
};

struct Stats {
    std::int64_t dense = 0, endgame = 0, blend = 0, repairs = 0;
    std::int64_t rounds = 0, chunks = 0, flips = 0, sparse = 0;
    std::int64_t path_steps = 0;
};

struct Solver {
    const Ints& x;
    const int n, L, p;
    Ints owner;
    Flags hole, pending;
    Stats stats;
    int remaining;
    explicit Solver(const Ints& labels)
        : x(labels), n(int(x.size())), L(cube_root(n)), p(L * L),
          owner(n, -1), hole(n, 1), pending(n, 1), remaining(n) {}

    int add(int a, int b) const { return a + b < n ? a + b : a + b - n; }
    int sub(int a, int b) const { return a >= b ? a - b : a - b + n; }
    Counts indicator(const Ints& A) const {
        Counts z(n);
        for (int v : A) ++z[v];
        return z;
    }
    Counts frequencies(const Ints& I) const {
        Counts f(n);
        for (int i : I) ++f[x[i]];
        return f;
    }
    Ints holes() const {
        Ints H;
        for (int v = 0; v < n; ++v) if (hole[v]) H.push_back(v);
        assert(int(H.size()) == remaining);
        return H;
    }
    void check() const {
#ifdef MODULAR_FAST_CHECKS
        Flags H(n, 1), free_idx(n, 1);
        for (int q = 0; q < n; ++q) if (owner[q] >= 0) {
            int i = owner[q];
            assert(i < n && free_idx[i]);
            int v = sub(q, x[i]);
            assert(H[v]);
            H[v] = free_idx[i] = 0;
        }
        assert(H == hole && free_idx == pending);
        assert(std::accumulate(hole.begin(), hole.end(), 0) == remaining);
#endif
    }

    // Follow the path from its end. A carry of -1 reverses it without
    // inserting a label. If write=false, only find the opposite endpoint.
    int path(int h, int v, int carry, bool write = true) {
        for (;;) {
            int q = sub(h, v);
            int i = owner[q];
            if (write) owner[q] = carry;
            if (i < 0) return v;
            ++stats.path_steps;
            v = sub(q, x[i]);
            carry = i;
        }
    }
    int insert(int i, int s, int t) {
        assert(pending[i] && hole[s] && hole[t] && s != t);
        pending[i] = hole[s] = hole[t] = 0;
        int u = path(add(x[i], add(s, t)), s, i);
        hole[u] = 1;
        --remaining;
        return u;
    }
    // Complete just the supplied list. Only use the forced last slot
    // when it is also the last missing label in the full problem.
    void singles(const Ints& indices) {
        if (indices.empty()) return;
        auto H = holes();
        for (int i : indices) {
            assert(pending[i] && !H.empty());
            int t = H.back();
            H.pop_back();
            if (H.empty()) {
                auto it = std::find(owner.begin(), owner.end(), -1);
                assert(it != owner.end() && sub(int(it - owner.begin()), t) == x[i]);
                *it = i;
                pending[i] = hole[t] = 0;
                --remaining;
            } else {
                H.back() = insert(i, H.back(), t);
            }
        }
        check();
    }


    template<class Rank>
    static Ints window(Ints list, int k, Rank rank) {
        assert(k > 0 && k <= int(list.size()));
        std::sort(list.begin(), list.end(), [&](int a, int b) {
            return rank(a) != rank(b) ? rank(a) < rank(b) : a < b;
        });
        int best = 0;
        auto width = [&](int j) { return rank(list[j+k-1]) - rank(list[j]); };
        for (int j = 1; j+k <= int(list.size()); ++j)
            if (width(j) < width(best)) best = j;
        return {list.begin()+best, list.begin()+best+k};
    }

    // One dense batch. A minimum-span window is no wider than a cell
    // with at least p entries. Store the bin convolutions only on this span.
    void dense_batch(const Ints& indices) {
        const int r = int(indices.size()), m = remaining;
        const bool tail = r < p;
        assert(r > 0 && r + p == m && L >= 2);
        if (tail) ++stats.endgame;
        else ++stats.dense;
        const Ints S = window(holes(), p, [](int a) { return a; });
        const Ints C = window(indices, std::min(p, r), [&](int i) { return x[i]; });
        const int lo = S.front(), width = S.back() - lo + 1, start = add(lo, lo);
        const int B = tail ? 1 : std::min(p, ceil_div(m, p));
        Ints boundaries(B + 1);
        for (int j = 0; j <= B; ++j) boundaries[j] = int(std::int64_t(p) * j / B);
        Counts all(width), q(n);
        Flags avail(n);
        for (int s : S) all[s-lo] = avail[s] = 1;
        vector<Counts> tables(B);
        for (int j = 0; j < B; ++j) {
            Counts bin(width);
            for (int a = boundaries[j]; a < boundaries[j+1]; ++a) bin[S[a]-lo] = 1;
            auto& Q = tables[j];
            Q = linear_product(bin, all);
            for (int a = boundaries[j]; a < boundaries[j+1]; ++a) --Q[2*(S[a]-lo)];
            for (int a = 0; a < int(Q.size()); ++a) q[(start+a)%n] += Q[a];
        }
        auto count = [&](int j, int w) {
            const auto& Q = tables[j];
            int a = sub(w, start);
            Count z = a < int(Q.size()) ? Q[a] : 0;
            if (a+n < int(Q.size())) z += Q[a+n];
            return z;
        };
        int K = int(std::count_if(q.begin(), q.end(), [](Count v) { return v > 0; }));
        assert(K > 0);
        const Count total = Count(p) * (p-1);
        const Count threshold = ceil_ratio(total, 2 * Count(K));
        Counts heavy(n);
        for (int w = 0; w < n; ++w) heavy[w] = q[w] >= threshold;
        auto hits = product(heavy, frequencies(C));
        int h = int(std::max_element(hits.begin(), hits.end()) - hits.begin());
        int limit = int(std::min<Count>(hits[h], ceil_ratio(total, 8 * Count(K))));
        limit = std::min(limit, tail ? L : ceil_div(m, L));
        assert(limit > 0);

        Fenwick used(n);
        int accepted = 0;
        for (int i : C) {
            const int w = sub(h, x[i]);
            if (!heavy[w]) continue;
            bool found = false;
            for (int j = 0; j < B && !found; ++j) {
                int l = S[boundaries[j]], u = S[boundaries[j+1]-1];
                int unavailable = used.interval(l, u) + used.interval(sub(w, u), sub(w, l));
                if (count(j, w) <= Count(unavailable)) continue;
                for (int a = boundaries[j]; a < boundaries[j+1]; ++a) {
                    int s = S[a], t = sub(w, s);
                    if (s == t || !avail[s] || !avail[t]) continue;
                    used.mark(s);
                    used.mark(t);
                    avail[s] = avail[t] = 0;
                    insert(i, s, t);
                    found = true;
                    break;
                }
                assert(found);
            }
            if (!found) throw std::logic_error("Missing dense pair");
            if (++accepted == limit) break;
        }
        assert(accepted == limit);
        check();
    }


    struct Pool {
        Ints P;
        Counts Q, D;
        Count e = 0, e_mix = 0;
    };
    struct Candidate { int start, end; };

    // Greedy path reversals. In quick mode a trial set of existing holes is
    // also allowed, provided its two measured energies meet the same bounds.
    Pool prepare(int m, const Ints& X, bool quick) {
        const int ell = int(X.size()), b = ceil_div(m, L), target = m/2;
        const Counts f = frequencies(X);
        auto evaluate = [&](Ints P) {
            Counts a = indicator(P);
            Pool result{std::move(P), product(a, a), product(a, f)};
            result.e = energy(result.Q);
            result.e_mix = energy(result.D);
            return result;
        };
        auto ok = [&](const Pool& pool) {
            return pool.e <= 32 * Count(b) * m * m &&
                   pool.e_mix <= 16 * Count(b) * m * ell;
        };
        if (quick) {
            auto H = holes();
            H.resize(target);
            auto trial = evaluate(std::move(H));
            if (ok(trial)) return trial;
        }
        Ints P;
        Counts a(n), Q(n), B(n);
        const Counts F = product(f, negate_domain(f));
        while (int(P.size()) < target) {
            ++stats.chunks;
            Counts U = product(Q, negate_domain(a)), V = product(a, F);
            Counts R(n), phi(n);
            for (int v = 0; v < n; ++v) {
                R[v] = owner[v] < 0;
                phi[v] = ell * U[v] + m * V[v];
            }
            const auto costs = product(R, phi);
            int h = int(std::min_element(costs.begin(), costs.end()) - costs.begin());
            vector<Candidate> candidates;
            for (int s = 0; s < n; ++s) if (hole[s] && !a[s]) {
                int v = path(h, s, -1, false);
                assert(!a[v] && owner[sub(h, v)] < 0);
                candidates.push_back({v, s});
            }
            for (int step = 0; step < b && int(P.size()) < target; ++step) {
                auto cost = [&](int v) { return ell * U[v] + m * V[v]; };
                assert(!candidates.empty());
                auto chosen = std::min_element(candidates.begin(), candidates.end(),
                        [&](Candidate c, Candidate d) { return cost(c.start) < cost(d.start); });
                auto [u, s] = *chosen;
                *chosen = candidates.back();
                candidates.pop_back();
                assert(cost(u) <= 14 * Count(b) * m * ell);
                assert(!a[u] && hole[s]);
#ifdef MODULAR_FAST_CHECKS
                Count exact_u = 0, exact_v = 0;
                for (int z : P) {
                    exact_u += Q[add(u, z)];
                    exact_v += F[sub(u, z)];
                }
                assert(U[u] == exact_u && V[u] == exact_v);
#endif
                int start = path(h, s, -1);
                if (start != u) throw std::logic_error("Changed candidate path");
                hole[s] = 0;
                hole[u] = 1;
                ++stats.flips;
                for (auto c : candidates) {
                    int v = c.start;
                    U[v] += 2 * B[sub(v, u)] + Q[add(v, u)] + a[sub(add(u, u), v)];
                    V[v] += F[sub(v, u)];
                }
                for (int z : P) {
                    Q[add(z, u)] += 2;
                    ++B[sub(z, u)];
                    ++B[sub(u, z)];
                }
                ++Q[add(u, u)];
                ++B[0];
                a[u] = 1;
                P.push_back(u);
            }
            check();
        }
        auto pool = evaluate(std::move(P));
        assert(ok(pool) && pool.Q == Q);
        return pool;
    }


    static void filter(Ints& list, const Flags& active) {
        list.erase(std::remove_if(list.begin(), list.end(),
                         [&](int v) { return !active[v]; }), list.end());
    }
    void sparse_round(int m, Ints& Y, bool quick) {
        ++stats.rounds;
        const int ell = int(Y.size());
        const Pool pool = prepare(m, Y, quick);
        Ints A = pool.P;
        Flags avail(n);
        for (int v : A) avail[v] = 1;
        while (2 * int(Y.size()) > ell) {
            ++stats.sparse;
            const int a = int(A.size()), y = int(Y.size());
            assert(3 * a >= m);
            const Count tau = std::max<Count>({1, ceil_ratio(4 * pool.e, Count(a) * (a-1)),
                                ceil_ratio(8 * pool.e_mix, Count(y) * (a-1))});
            auto I = indicator(A), f = frequencies(Y);
            auto pairs = product(I, I), mixed = product(I, f);
            for (int s : A) --pairs[add(s, s)];
            for (int w = 0; w < n; ++w) {
                if (pool.Q[w] > tau) pairs[w] = 0;
                if (pool.D[w] <= tau) mixed[w] = 0;
            }
            auto positive = product(pairs, f), negative = product(mixed, I);
            int h = -1;
            Count best = 0;
            for (int v = 0; v < n; ++v) if (positive[v] > 2 * negative[v] + best) {
                h = v;
                best = positive[v] - 2 * negative[v];
            }
            if (h < 0) throw std::logic_error("No positive sparse score");
            assert(2 * best * n >= Count(y) * a * (a-1));
            int accepted = 0;
            for (int i : Y) {
                int w = sub(h, x[i]);
                if (pool.Q[w] > tau) continue;
                for (int s : A) if (avail[s]) {
                    int t = sub(w, s);
                    if (s == t || !avail[t] || pool.D[add(x[i], s)] > tau ||
                            pool.D[add(x[i], t)] > tau) continue;
                    insert(i, s, t);
                    avail[s] = avail[t] = 0;
                    ++accepted;
                    break;
                }
            }
            if (!accepted) throw std::logic_error("Empty sparse batch");
            assert(5 * tau * accepted >= best);
            filter(A, avail);
            filter(Y, pending);
            check();
        }
    }

    void complete(Ints prefix, bool quick) {
        while (int(prefix.size()) >= std::max(L, 32)) {
            int m = int(prefix.size());
            assert(m == remaining && m <= p);
            Ints Y(prefix.end() - m/16, prefix.end());
            prefix.resize(m - m/16);
#ifdef MODULAR_FAST_CHECKS
            auto f = frequencies(Y);
            for (auto v : f) assert(v <= Count(ceil_div(m, L)));
#endif
            while (!Y.empty()) sparse_round(m, Y, quick);
        }
        singles(prefix);
    }

    // Sort by occurrence number. Reserve the longest permitted level.
    void construct(bool quick) {
        Ints order(n);
        std::iota(order.begin(), order.end(), 0);
        if (L < 2) { singles(order); return; }
        Ints f(n), level(n), cumulative(L + 1);
        for (int i = 0; i < n; ++i) {
            level[i] = ++f[x[i]];
            if (level[i] <= L) ++cumulative[level[i]];
        }
        std::partial_sum(cumulative.begin(), cumulative.end(), cumulative.begin());
        std::stable_sort(order.begin(), order.end(), [&](int i, int j) { return level[i] < level[j]; });
        int c = L;
        while (c && cumulative[c] < c * L) --c;
        int len = std::min(p, cumulative[c]);
        Ints other(order.begin() + len, order.end());
        order.resize(len);
#ifdef MODULAR_FAST_CHECKS
        std::fill(f.begin(), f.end(), 0);
        for (int j = 0; j < len; ++j) {
            int v = x[order[j]];
            ++f[v];
            assert(f[v] <= ceil_div(j+1, L));
        }
#endif
        if (c == L) {
            while (!other.empty()) {
                dense_batch(other);
                filter(other, pending);
            }
        } else {
            ++stats.blend;
            owner = blend_partial(x, other);
            for (int q = 0; q < n; ++q) if (owner[q] >= 0) {
                int i = owner[q];
                assert(level[i] > c && pending[i] && hole[sub(q, x[i])]);
                pending[i] = hole[sub(q, x[i])] = 0;
                --remaining;
            }
            check();
            filter(other, pending);
            stats.repairs += std::int64_t(other.size());
            singles(other);
        }
        complete(std::move(order), quick);
    }
};
} // namespace fast_detail

// The input is reduced modulo n. An empty result means infeasibility.
// On success return a = q, with b[i] = x[i] - a[i] (mod n).
inline std::vector<int> solve_fast(const std::vector<int>& x, bool quick = false,
                                   fast_detail::Stats* stats = nullptr) {
    if (x.empty() || x.size() > fast_detail::max_n) throw std::invalid_argument("Invalid length");
    const int n = int(x.size());
    std::int64_t sum = 0;
    for (int v : x) {
        if (v < 0 || v >= n) throw std::invalid_argument("Unreduced residue");
        sum += v;
    }
    if (stats) *stats = {};
    if (sum % n) return {};
    fast_detail::Solver solver(x);
    solver.construct(quick);
    solver.check();
    assert(solver.remaining == 0);
    if (stats) *stats = solver.stats;
    std::vector<int> a(n);
    for (int q = 0; q < n; ++q) a[solver.owner[q]] = q;
    return a;
}
} // namespace modular

#endif

