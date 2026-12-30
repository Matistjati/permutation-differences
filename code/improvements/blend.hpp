#ifndef MODULARGAME_IMPROVEMENTS_BLEND_HPP
#define MODULARGAME_IMPROVEMENTS_BLEND_HPP

// Exact small-support preassignment for the modular permutation problem.
// C++17 with GMP. Link the final executable with -lgmpxx -lgmp.
// Define MODULAR_BLEND_CHECKS for additional internal consistency checks.

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <numeric>
#include <utility>
#include <vector>
#include <gmpxx.h>

namespace modular {
namespace blend_detail {
using std::vector;
using Integer = mpz_class;
using Matrix = vector<vector<Integer>>;

// The determinant identities and Cramer's rule guarantee exact division.
inline void divide_exactly(Integer& a, const Integer& b) {
    assert(b > 0);
#ifdef MODULAR_BLEND_CHECKS
    assert(mpz_divisible_p(a.get_mpz_t(), b.get_mpz_t()));
#endif
    mpz_divexact(a.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
}

// Preserve A*lambda and 0 <= lambda <= 1, with at most d fractional
// coordinates at exit. Both the input and output lambda use one common
// positive denominator Q. A is d x r and passed by value as scratch.
inline void compress(Matrix z, vector<Integer>& numerators, Integer& Q) {
    const int d = int(z.size()), r = int(numerators.size());
    assert(Q > 0);
    if (r <= d) return;
#ifdef MODULAR_BLEND_CHECKS
    const auto original = z;
    const auto old_num = numerators;
    const Integer old_Q = Q;
    for (const auto& row : z) assert(int(row.size()) == r);
#endif

    // U starts as the d x d identity, representing d artificial variables
    // fixed to zero. D = abs(det U). For unprocessed columns z = D U^-1 A.
    // The basic weights are values[i]/(Q*D). Nonbasic ones retain denominator Q.
    Integer D = 1, scale = Q;
    vector<int> basis(d, -1);
    vector<Integer> values(d);

    for (int j = 0; j < r; ++j) {
        assert(0 <= numerators[j] && numerators[j] <= Q);

        // Increase lambda_j. The step size is num/(Q*den).
        int pivot = -1;
        Integer num = Q - numerators[j], den = 1;
        for (int i = 0; i < d; ++i) {
            const Integer& rate = z[i][j];
            if (rate == 0) continue;
            if (basis[i] == -1) {
                // A zero-length pivot removes a blocking artificial variable.
                pivot = i;
                num = 0;
                den = abs(rate);
                break;
            }
            Integer gap = values[i];
            if (rate < 0) gap = scale - gap;
            if (gap * den < num * abs(rate)) {
                pivot = i;
                num = std::move(gap);
                den = abs(rate);
            }
        }

        if (pivot == -1) {
            for (int i = 0; i < d; ++i) values[i] -= num * z[i][j];
            numerators[j] = Q;
            continue;
        }

        // Replace basis column pivot by column j. The new determinant has
        // magnitude den. The sign normalization keeps all denominators positive.
        const bool negative = z[pivot][j] < 0;
        if (basis[pivot] >= 0)
            numerators[basis[pivot]] = negative ? Q : Integer(0);
        if (negative)
            for (int k = j + 1; k < r; ++k) z[pivot][k] = -z[pivot][k];

        for (int i = 0; i < d; ++i) if (i != pivot) {
            values[i] = den * values[i] - z[i][j] * num;
            divide_exactly(values[i], D);
            for (int k = j + 1; k < r; ++k) {
                z[i][k] = den * z[i][k] - z[i][j] * z[pivot][k];
                divide_exactly(z[i][k], D);
            }
        }
        values[pivot] = den * numerators[j] + num;
        basis[pivot] = j;
        D = std::move(den);
        scale = Q * D;
    }

    for (Integer& v : numerators) v *= D;
    for (int i = 0; i < d; ++i) if (basis[i] >= 0)
        numerators[basis[i]] = std::move(values[i]);
    Q = std::move(scale);

#ifdef MODULAR_BLEND_CHECKS
    int fractional = 0;
    for (const auto& a : numerators) {
        assert(0 <= a && a <= Q);
        fractional += (0 < a && a < Q);
    }
    assert(fractional <= d);
    for (const auto& row : original) {
        Integer old_value = 0, new_value = 0;
        for (int j = 0; j < r; ++j) {
            old_value += row[j] * old_num[j];
            new_value += row[j] * numerators[j];
        }
        assert(old_value * Q == new_value * old_Q);
    }
#endif
}

struct Permutation {
    vector<int> dest;
    vector<int> color; // indices in the support list, or -1 for a dummy
};

struct Interval {
    int lo;
    int hi; // half-open
};

// Order sources by the cycles of B^-1 A. Here A and B have identical domains.
inline vector<int> cycle_order(const Permutation& A, const Permutation& B) {
    int n = int(A.dest.size());
    vector<int> inv(n), order;
    vector<char> seen(n);
    order.reserve(n);
    for (int p = 0; p < n; ++p) inv[B.dest[p]] = p;
    for (int p = 0; p < n; ++p) if (!seen[p]) {
        for (int v = p; !seen[v]; v = inv[A.dest[v]]) {
            order.push_back(v);
            seen[v] = true;
        }
    }
    assert(int(order.size()) == n);
    return order;
}

// Blend according to the weights left_count/total and 1-left_count/total.
inline Permutation merge(Permutation A, const Permutation& B,
                         int first_color, int last_color,
                         int left_count, int total) {
    const int n = int(A.dest.size());
    const int d = last_color - first_color + 1; // extra dummy color
    const auto order = cycle_order(A, B);
    auto color = [&](int c) {
        assert(c == -1 || (first_color <= c && c < last_color));
        return c < 0 ? d - 1 : c - first_color;
    };

#ifdef MODULAR_BLEND_CHECKS
    vector<std::int64_t> target(d);
    for (int p = 0; p < n; ++p) {
        target[color(A.color[p])] += left_count;
        target[color(B.color[p])] += total - left_count;
    }
    int depth = 0;
#endif

    vector<char> choose_a(n, false);
    vector<Interval> intervals{{0, n}};
    vector<Integer> weights{Integer(left_count)};
    Integer Q = total;
    // At each level only the still-fractional intervals split.
    for (int length = n; length > 1 && !intervals.empty();
         length = (length - 1) / 2 + 1) {
#ifdef MODULAR_BLEND_CHECKS
        ++depth;
#endif
        vector<Interval> pieces;
        vector<Integer> nums;
        for (int j = 0; j < int(intervals.size()); ++j) {
            auto [lo, hi] = intervals[j];
            int mid = lo + (hi - lo) / 2;
            if (mid != lo) {
                pieces.push_back({lo, mid});
                nums.push_back(weights[j]);
            }
            pieces.push_back({mid, hi});
            nums.push_back(weights[j]);
        }
        if (int(pieces.size()) > d) {
            Matrix columns(d, vector<Integer>(pieces.size()));
            for (int j = 0; j < int(pieces.size()); ++j) {
                for (int a = pieces[j].lo; a < pieces[j].hi; ++a) {
                    int p = order[a];
                    ++columns[color(A.color[p])][j];
                    --columns[color(B.color[p])][j];
                }
            }
            compress(std::move(columns), nums, Q);
        }
        intervals.clear();
        weights.clear();
        for (int j = 0; j < int(pieces.size()); ++j) {
            if (nums[j] == Q) {
                for (int a = pieces[j].lo; a < pieces[j].hi; ++a)
                    choose_a[order[a]] = true;
            } else if (nums[j] != 0) {
                intervals.push_back(pieces[j]);
                weights.push_back(std::move(nums[j]));
            }
        }
        assert(int(intervals.size()) <= d);
    }

    for (int j = 0; j < int(intervals.size()); ++j) {
        assert(intervals[j].hi - intervals[j].lo == 1);
        choose_a[order[intervals[j].lo]] = (2 * weights[j] >= Q);
    }

    // Discard one occurrence of every repeated destination and complete
    // the permutation by pairing vacant sources and destinations as dummies.
    vector<char> used(n);
    for (int p = 0; p < n; ++p) {
        if (!choose_a[p]) {
            A.dest[p] = B.dest[p];
            A.color[p] = B.color[p];
        }
        int q = A.dest[p];
        if (used[q]) {
            A.dest[p] = -1;
            A.color[p] = -1;
        } else used[q] = true;
    }
    int next = 0;
    for (int p = 0; p < n; ++p) if (A.dest[p] == -1) {
        while (used[next]) ++next;
        A.dest[p] = next++;
    }

#ifdef MODULAR_BLEND_CHECKS
    std::fill(used.begin(), used.end(), false);
    for (int p = 0; p < n; ++p) {
        assert(!used[A.dest[p]]);
        used[A.dest[p]] = true;
        target[color(A.color[p])] -= total;
    }
    std::int64_t error = 0;
    for (auto v : target) error += v < 0 ? -v : v;
    assert(error <= 2LL * d * (depth + 1) * total);
#endif
    return A;
}
} // namespace blend_detail

// x holds all n indexed group elements. indices lists distinct input indices
// to preassign. add(p,g) computes p+g in this indexing.
// The result is a length-n array, owner[q] either -1 or an index i in indices.
// All occupied q have distinct sources q-x[i]. At most O(s log(n+1)) requested
// indices are missing when the requested labels have s distinct values.
template<class Add>
std::vector<int> blend_partial(const std::vector<int>& x,
                               const std::vector<int>& indices, Add add) {
    using std::vector;
    using blend_detail::Permutation;
    const int n = int(x.size());
    vector<int> owner(n, -1);
    if (indices.empty()) return owner;
    vector<int> head(n, -1), link(n, -2), counts(n), support, prefix{0};
    for (int i : indices) {
        assert(i >= 0 && i < n && link[i] == -2);
        int a = x[i];
        assert(a >= 0 && a < n);
        link[i] = head[a];
        head[a] = i;
        ++counts[a];
    }
    for (int a = 0; a < n; ++a) if (counts[a]) {
        support.push_back(a);
        prefix.push_back(prefix.back() + counts[a]);
    }
    auto build = [&](auto&& recurse, int lo, int hi) -> Permutation {
        if (hi - lo == 1) {
            Permutation leaf{vector<int>(n), vector<int>(n, lo)};
            for (int p = 0; p < n; ++p) leaf.dest[p] = add(p, support[lo]);
            return leaf;
        }
        int mid = lo + (hi - lo) / 2;
        auto A = recurse(recurse, lo, mid);
        auto B = recurse(recurse, mid, hi);
        return blend_detail::merge(std::move(A), B, lo, hi,
                                    prefix[mid] - prefix[lo], prefix[hi] - prefix[lo]);
    };
    auto result = build(build, 0, int(support.size()));
    for (int p = 0; p < n; ++p) if (result.color[p] >= 0) {
        int a = support[result.color[p]], q = result.dest[p];
        assert(add(p, a) == q);
        if (head[a] != -1) {
            owner[q] = head[a];
            head[a] = link[head[a]];
        }
    }
    return owner;
}

// Convenience overload for addition modulo n.
inline std::vector<int> blend_partial(const std::vector<int>& x,
                                      const std::vector<int>& indices) {
    const int n = int(x.size());
    return blend_partial(x, indices, [n](int p, int a) {
        return int((std::int64_t(p) + a) % n);
    });
}
} // namespace modular

#endif
