// Literal finite checks for path-appendix.tex. No external dependencies.
// Compile at the workspace root with assertions enabled.
// g++ -std=c++17 -O3 -Wall -Wextra -pedantic lower/check_path.cpp -o /tmp/check_path
// /tmp/check_path
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

namespace {
constexpr int a = 28;
constexpr int p = 29;
constexpr int layers = 28;
enum Kind { Reflect, SwapU, SwapPlus, SwapMinus, Twice, Half, Base };
struct Op {
    Kind kind;
    int first = 0, second = 0;
};
using Word = std::vector<Op>;

void append(Word& v, const Word& more) {
    v.insert(v.end(), more.begin(), more.end());
}

Word inverse(Word v) {
    std::reverse(v.begin(), v.end());
    for (auto& op : v) {
        assert(op.kind != Base);
        if (op.kind == Twice) op.kind = Half;
        else if (op.kind == Half) op.kind = Twice;
    }
    return v;
}

Word commutator(const Word& x, const Word& y) {
    // Operations are stored in chronological order.
    Word v = inverse(y);
    append(v, inverse(x));
    append(v, y);
    append(v, x);
    return v;
}

Word program() {
    Word v{{Reflect}, {Reflect}};
    for (int i : {1, 3}) {
        int j = i + 1;
        Word A{{SwapU, 0, i}};
        Word B{{Reflect}, {SwapU, 5 - i, 5 - j}, {Reflect}};
        Word C{{Twice}, {Reflect}, {i == 1 ? SwapPlus : SwapMinus, 0, 5 - i},
               {Reflect}, {Half}};
        append(v, commutator(commutator(A, B), C));
    }
    append(v, {{Base}, {Reflect}, {Reflect}});
    return v;
}

int select_modulus() {
    for (int P = 1; ; P += 140) {
        if (P <= 4 * p * p) continue;
        int length = (5 * P - 3 * a) / 2 + 2;
        if (std::gcd(P, 11 * 13 * 31) != 1) continue;
        if (std::gcd(length, 13 * 31) != 1) continue;
        if (std::gcd(length + 1, 13 * 31) != 1) continue;
        return P;
    }
}

struct Example {
    int P, size, n, len_plus, len_minus;
    std::vector<int> U, base, full_owner, owner, point;
    std::vector<bool> marked;
    std::vector<std::vector<int>> tau;

    Example() : P(select_modulus()), size(5 * P), n(layers * size),
                len_plus((size - 3 * a) / 2 + 2), len_minus(len_plus + 1),
                base(size), full_owner(n), owner(n), point(n, -1), marked(P),
                tau(layers, std::vector<int>(size)) {
        for (int i = 1; i <= a; ++i) {
            int y = 2 * p * i + (i * i) % p;
            U.push_back(y);
            marked.at(y) = true;
        }
        std::set<int> sums;
        for (int s : U) for (int u : U) if (s <= u)
            assert(sums.insert((s + u) % P).second);
        build_cycles();
        build_layers();
        build_owners();
    }

    void build_cycles() {
        std::iota(base.begin(), base.end(), 0);
        std::vector<int> plus, minus;
        for (int y : U) {
            plus.push_back(5 * y + 1);
            minus.push_back(5 * y + 3);
        }
        for (int v = 0; v < size; ++v) {
            if (marked[v / 5]) continue;
            if (int(plus.size()) < len_plus - 2) plus.push_back(v);
            else minus.push_back(v);
        }
        assert(int(plus.size()) == len_plus - 2);
        assert(int(minus.size()) == len_minus - 2);
        for (const auto& cycle : {plus, minus})
            for (std::size_t i = 0; i < cycle.size(); ++i)
                base[cycle[i]] = cycle[(i + 1) % cycle.size()];
    }

    int apply(Op op, int v) const {
        int y = v / 5, j = v % 5;
        if (op.kind == Base) return base[v];
        if (op.kind == Twice) return (2 * y % P) * 5 + j;
        if (op.kind == Half) return ((y % 2 ? P + y : y) / 2) * 5 + j;
        bool active = op.kind == SwapU ? marked[y] :
                      op.kind == SwapPlus ? y <= P / 2 : y > P / 2;
        if (active && (j == op.first || j == op.second))
            j = op.first + op.second - j;
        return 5 * y + j;
    }

    void build_layers() {
        for (auto& row : tau) std::iota(row.begin(), row.end(), 0);
        int layer = -1;
        for (auto op : program()) {
            if (op.kind == Reflect) {
                ++layer;
                continue;
            }
            for (auto& v : tau.at(layer)) v = apply(op, v);
        }
        assert(layer == layers - 1);
        for (const auto& row : tau) {
            std::vector<bool> seen(size);
            for (int v : row) {
                assert(!seen.at(v));
                seen[v] = true;
            }
        }
        for (int v = 0; v < size; ++v) assert(tau.back()[v] == v);
    }

    bool hole(int i) const {
        return i % layers == 0 && i % 5 == 0 && marked[i % P];
    }

    void build_owners() {
        // Convert every group point to its literal cyclic index.
        for (int i = 0; i < n; ++i) {
            int pos = (i % layers) * size + 5 * (i % P) + (i % 5);
            assert(point[pos] == -1);
            point[pos] = i;
        }
        std::int64_t sum = 0;
        int unused = 0;
        std::vector<bool> seen(n);
        for (int q = 0; q < n; ++q) {
            int j = (layers - q % layers) % layers;
            int v = tau[j][5 * (q % P) + (q % 5)];
            int at = point[((j + 1) % layers) * size + v];
            assert(!seen.at(at));
            seen[at] = true;
            full_owner[q] = at;
            owner[q] = hole(at) ? -1 : at;
            if (owner[q] < 0) {
                ++unused;
                assert(q % layers == 1 && q % 5 == 0 && marked[q % P]);
            } else {
                sum += q - owner[q];
            }
        }
        assert(unused == a && sum % n == 0);
    }

    int cycle_length(int s, int u) const {
        return (u - s + P) % P <= P / 2 ? len_plus : len_minus;
    }

    void literal_base() const {
        std::int64_t traversed = 0;
        for (int s : U) for (int u : U) {
            int cur = point[5 * s], h = (cur + point[5 * u]) % n;
            int steps = 0;
            while (true) {
                int q = h - cur;
                if (q < 0) q += n;
                cur = owner[q];
                if (cur < 0) break;
                ++steps;
                assert(steps < n);
            }
            assert(steps + 1 == layers * cycle_length(s, u));
            traversed += steps;
        }
        std::cout << "Base cyclic order " << n << ", " << a << " holes, "
                  << traversed << " backwards arcs across all ordered choices, "
                  << "diagonal included\n";
    }

    void lifted(int b, int t) const {
        const int k = b * t, m = a * b;
        assert(std::gcd(n, k) == 1);
        assert(std::gcd(t, len_plus) == 1 && std::gcd(t, len_minus) == 1);
        assert((m % layers) == 0 && k % 2 == 1);
        for (int d = 1; d <= std::min(m, k); ++d) {
            std::vector<int> values;
            if (d % 2) values.push_back(0);
            for (int i = 1; i <= d / 2; ++i) {
                values.push_back(i);
                values.push_back(k - i);
            }
            while (int(values.size()) < m) {
                if (d % 2) values.push_back(0);
                else {
                    values.push_back(1);
                    values.push_back(k - 1);
                }
            }
            assert(int(values.size()) == m);
            assert(int(std::set<int>(values.begin(), values.end()).size()) == d);
            assert(std::accumulate(values.begin(), values.end(), 0) % k == 0);
        }
        // Every possible last-coordinate parameter and starting value.
        for (int x = 0; x < k; ++x) for (int z = 0; z < k; ++z) {
            int w = z;
            for (int j = 0; j < layers; ++j)
                w = (x - w - int(j == 26) + k) % k;
            assert(w == (z + 1) % k);
        }
        // Literal full backwards steps for representative lifts.
        std::int64_t traversed = 0;
        for (int trial = 0; trial < 8; ++trial) {
            int s = U[(trial * 11) % a], u = U[(trial * 3 + 1) % a];
            if (b > 1 && trial == 1) u = s;
            int cur = point[5 * s], h = (cur + point[5 * u]) % n;
            int z = (trial % b) * t;
            int x = (z + ((trial + 1) % b) * t + trial * 7) % k;
            int steps = 0;
            while (true) {
                int q = h - cur;
                if (q < 0) q += n;
                z = (x - z - int(q % layers == 2) + k) % k;
                cur = full_owner[q];
                if (owner[q] < 0 && z % t == 0) break;
                ++steps;
                assert(steps < n * k);
            }
            assert(steps + 1 == layers * t * cycle_length(s, u));
            traversed += steps;
        }
        std::cout << "Lift b=" << b << ", t=" << t << ", "
                  << traversed << " backwards arcs on eight samples\n";
    }
};
}

int main() {
#ifdef NDEBUG
    std::cerr << "Run with assertions enabled.\n";
    return 2;
#endif
    const Example example;
    example.literal_base();
    for (auto [b, t] : {std::pair{11, 1}, {1, 31}, {11, 13}})
        example.lifted(b, t);
    return 0;
}
