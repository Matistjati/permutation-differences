// Randomized construction using the most frequent displacements.
// C++17. Requires cyclic residues in [0,n). A partial realization
// is carried by a permutation sigma with a set of unoccupied sources.
#ifndef MODULAR_FREQUENT_HPP
#define MODULAR_FREQUENT_HPP

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <limits>
#include <numeric>
#include <random>
#include <utility>
#include <vector>

namespace modular {
namespace frequent_detail {
using std::vector;
using i64 = std::int64_t;
struct Stats {
    int width = 0, phases = 0, holes = 0;
    i64 trials = 0, work = 0, opened = 0, cycles = 0;
    i64 cuts = 0, split = 0, updated = 0, direct = 0;
};
// Bounds on 2^(k+1), the deficit list length and e * 2^(k+1).
constexpr int max_n = std::numeric_limits<int>::max() / 4;

struct Step {
    int tail, head, index;  // index into the current deficit list
};

// Generator supplies the independent uniform draws in the proof.
// The optional audit checks every state after each nonempty update.
template<class Generator, bool audit = false>
struct Constructor {
    const int n;
    Generator& rng;
    Stats& stats;
    using Pair = std::array<int, 2>;
    vector<int> f, goal, top, sigma, inverse, pos, deficit;
    vector<vector<int>> assigned;
    vector<char> active;
    int width = 0, mass = 0;
    // Scratch entries are reset as soon as the corresponding block is done.
    vector<int> seen, next;
    vector<Pair> in, out;
    vector<Step> path, removed, chosen, trajectory;
    int mark = -1;

    Constructor(const vector<int>& x, Generator& random, Stats& counters)
        : n(int(x.size())), rng(random), stats(counters), f(n), goal(n),
          sigma(n), inverse(n), pos(n, -1), assigned(n), active(n),
          seen(n, -1), next(n, -1), in(n, Pair{-1,-1}), out(in) {
        assert(n > 0 && n <= max_n);
        for (int v : x) { assert(0 <= v && v < n); ++f[v]; }
        for (int v = 0; v < n; ++v) if (f[v]) top.push_back(v);
        std::sort(top.begin(), top.end(), [&](int a, int b) {
            return f[a] != f[b] ? f[a] > f[b] : a < b;
        });
        do { mass += f[top[width++]]; } while (i64(mass)*width < n);
        top.resize(width);
        stats.width = width;
        for (int p = 0; p < n; ++p) assign(p, add(p, top.front()));
    }

    int add(int a, int b) const { return a+b < n ? a+b : a+b-n; }
    int sub(int a, int b) const { return a < b ? a-b+n : a-b; }
    int value(int p) const { return sub(sigma[p], p); }
    int count(int v) const { return int(assigned[v].size()); }
    bool target(int p) const { return pos[p] >= 0 && active[value(p)]; }
    int below(int a) {
        assert(a > 0);
        return std::uniform_int_distribution<int>(0, a-1)(rng);
    }

    void assign(int p, int q) {
        assert(pos[p] < 0);
        sigma[p] = q; inverse[q] = p;
        int v = value(p);
        pos[p] = count(v);
        assigned[v].push_back(p);
    }
    void drop(int p) {
        int v = value(p);
        assert(pos[p] >= 0);
        if (count(v) <= goal[v]) deficit.push_back(v);
        int last = assigned[v].back();
        assigned[v][pos[p]] = last; pos[last] = pos[p];
        auto& bin = assigned[v];
        bin.pop_back(); pos[p] = -1;
        if (bin.capacity() > 8 && 4*bin.size() < bin.capacity())
            vector<int>(bin).swap(bin);
    }

    void check_state() const {
        if constexpr (audit) {
            vector<int> balance = goal;
            for (int p = 0; p < n; ++p) {
                assert(inverse[sigma[p]] == p);
                if (pos[p] >= 0) {
                    int v = value(p);
                    assert(assigned[v][pos[p]] == p);
                    --balance[v];
                }
                assert(seen[p] == -1 && next[p] == -1);
                assert(in[p][0] == -1 && out[p][0] == -1);
            }
            int excess = 0;
            for (int v = 0; v < n; ++v) {
                assert(goal[v] - balance[v] == count(v));
                if (balance[v] < 0) {
                    assert(std::find(top.begin(), top.end(), v) != top.end());
                    excess -= balance[v]; balance[v] = 0;
                }
            }
            for (int v : deficit) --balance[v];
            assert(std::count(balance.begin(), balance.end(), 0) == n);
            assert(excess >= 0);
        }
    }

    // Apply vertex-disjoint cycles and paths, optionally opening one hole
    // by first deleting the old edge at the start of an occupied segment.
    void apply(const vector<Step>& moves, int open = -1) {
        vector<int> indices, destinations;
        indices.reserve(moves.size()); destinations.reserve(moves.size());
        for (const Step& a : moves) {
            assert(a.index >= 0 && a.index < int(deficit.size()));
            assert(pos[a.head] >= 0 && next[a.tail] == -1);
            assert(add(a.tail, deficit[a.index]) == sigma[a.head]);
            indices.push_back(a.index);
            destinations.push_back(sigma[a.head]);
            next[a.tail] = a.head;
        }
        // Earlier positions in the list are unaffected by later swaps.
        std::sort(indices.rbegin(), indices.rend());
        assert(std::adjacent_find(indices.begin(), indices.end()) == indices.end());
        for (int i : indices) {
            deficit[i] = deficit.back(); deficit.pop_back();
        }
        if (open != -1) { drop(open); ++stats.opened; }
        // Complete each open path by transferring its start's unused
        // destination to its end. Save all transfers before writing sigma.
        vector<std::pair<int,int>> transfer;
        for (const Step& a : moves) if (pos[a.tail] < 0) {
            int p = a.tail;
            while (next[p] != -1) p = next[p];
            transfer.emplace_back(p, sigma[a.tail]);
        }
        for (const Step& a : moves) drop(a.head);
        for (std::size_t i = 0; i < moves.size(); ++i) {
            assign(moves[i].tail, destinations[i]);
            next[moves[i].tail] = -1;
        }
        for (auto [p,q] : transfer) {
            assert(pos[p] < 0);
            sigma[p] = q; inverse[q] = p;
        }
        stats.updated += moves.size();
        check_state();
    }

    // Simplify a dyadic block into one simple path. Collect all edges
    // assigned to the block containing the marked edge when that edge
    // is erased. Positions in the stack refer to vertices, not edges.
    void simplify(int first, int size) {
        if (first >= int(trajectory.size()) || !chosen.empty()) return;
        if (size == 1) {
            Step a = trajectory[first];
            if (a.tail != a.head) path.push_back(a);
            else if (a.index == mark) chosen.push_back(a);
            return;
        }
        int base = int(path.size());
        simplify(first, size/2);
        int middle = int(path.size());
        simplify(first+size/2, size/2);
        if (!chosen.empty() || base == middle || middle == int(path.size())) return;

        int start = path[base].tail, top_pos = base;
        assert(seen[start] == -1);
        seen[start] = base;
        removed.clear();
        bool found = false;
        auto erase = [&](Step a) {
            removed.push_back(a);
            if (a.index == mark) found = true;
        };
        for (int j = base; j < int(path.size()); ++j) {
            Step a = path[j];
            assert(seen[a.tail] == top_pos);
            int k = seen[a.head];
            if (k == -1) {
                path[top_pos++] = a; seen[a.head] = top_pos;
            } else {
                assert(base <= k && k <= top_pos);
                erase(a);
                while (top_pos > k) {
                    Step b = path[--top_pos];
                    seen[b.head] = -1;
                    erase(b);
                }
            }
        }
        path.resize(top_pos);
        for (int i = base; i < top_pos; ++i) seen[path[i].head] = -1;
        seen[start] = -1;
        if (found) chosen.swap(removed);
    }

    // Split a balanced directed multigraph of maximum degree two into
    // permutations by alternating on its bipartite incidence cycles.
    void use_closed() {
        int n_real = int(chosen.size()), weight[2]{};
        vector<int> vertices;
        auto link = [](Pair& p, int i) {
            assert(p[1] == -1);
            p[p[0] != -1] = i;
        };
        for (int i = 0; i < n_real; ++i) {
            const Step& a = chosen[i];
            if (out[a.tail][0] == -1) vertices.push_back(a.tail);
            link(out[a.tail], i); link(in[a.head], i);
        }
        bool degree_two = false;
        for (int p : vertices) {
            assert(in[p][0] >= 0);
            assert((out[p][1] == -1) == (in[p][1] == -1));
            if (out[p][1] != -1) { degree_two = true; continue; }
            in[p][1] = out[p][1] = int(chosen.size());
            chosen.push_back({p, p, -1});
        }
        vector<int> side(chosen.size(), -1), todo;
        for (int a = 0; a < int(chosen.size()); ++a) if (side[a] == -1) {
            side[a] = 0; todo.push_back(a);
            while (!todo.empty()) {
                int i = todo.back(); todo.pop_back();
                Step edge = chosen[i];
                if (i < n_real && target(edge.head)) ++weight[side[i]];
                for (const Pair& ends : {out[edge.tail], in[edge.head]}) {
                    int j = ends[ends[0] == i];
                    assert(j != i && j >= 0);
                    if (side[j] < 0) {
                        side[j] = side[i] ^ 1;
                        todo.push_back(j);
                    }
                    assert(side[j] != side[i]);
                }
            }
        }
        for (int p : vertices) in[p] = out[p] = Pair{-1,-1};
        int take = weight[1] > weight[0];
        assert(weight[take] > 0);
        vector<Step> moves;
        for (int i = 0; i < n_real; ++i) {
            if (side[i] == take && pos[chosen[i].head] >= 0)
                moves.push_back(chosen[i]);
        }
        ++stats.cycles; stats.split += degree_two;
        apply(moves);
    }

    bool use_root(int r) {
        int weight = 0;
        for (const Step& a : path) weight += target(a.head);
        if (weight < r) return false;
        int i = 0, first = -1, last = -1, in_segment = 0;
        if (pos[path.front().tail] >= 0) {
            while (i < int(path.size()) && pos[path[i].head] >= 0) {
                if (target(path[i].head)) {
                    if (first == -1) first = i;
                    if (++in_segment >= (r+1)/2) { last = i; break; }
                }
                ++i;
            }
        }
        if (last != -1) {
            vector<Step> segment(path.begin()+first+1, path.begin()+last+1);
            apply(segment, path[first].head);
        } else {
            vector<Step> moves;
            for (; i < int(path.size()); ++i)
                if (pos[path[i].head] >= 0) moves.push_back(path[i]);
            ++stats.cuts;
            apply(moves);
        }
        return true;
    }

    int visit(int total) {
        int k = below(total);
        for (int v : top) if (active[v]) {
            if (k < count(v)) return assigned[v][k];
            k -= count(v);
        }
        assert(false);
        return -1;
    }

    bool trial(int D, int e, int r, int total) {
        ++stats.trials;
        int root_size = 1;
        while (root_size < D) root_size *= 2;
        // The inverse distribution function for the maximum level.
        i64 z = std::uniform_int_distribution<i64>(1, i64(e)*2*root_size)(rng);
        int scale = 2*root_size;
        while (z > i64(n)*width) {
            z = (z+1)/2; scale /= 2;
        }
        assert(scale >= 1);
        bool full = scale > root_size;
        int b = std::min(scale, root_size);
        mark = below(D);
        int lo = mark / b * b, hi = std::min(lo+b, D);
        int p = visit(total), q = p;
        trajectory.resize(hi-lo);
        for (int i = mark; i >= lo; --i) {
            int v = sub(sigma[p], deficit[i]);
            trajectory[i-lo] = {v, p, i};
            p = v;
        }
        for (int i = mark+1; i < hi; ++i) {
            int v = inverse[add(q, deficit[i])];
            trajectory[i-lo] = {q, v, i};
            q = v;
        }
        stats.work += hi-lo;
        chosen.clear(); path.clear();
        simplify(0,b);
        if (!chosen.empty()) { use_closed(); return true; }
        return full && use_root(r);
    }

    void phase(int D) {
        ++stats.phases;
        goal = f;
        for (int v : top) goal[v] += int((i64(D)*f[v]+mass-1)/mass);
        deficit.clear();
        for (int v = 0; v < n; ++v) if (goal[v] > count(v))
            deficit.insert(deficit.end(), goal[v]-count(v), v);
        check_state();
        int e = 0;
        for (int v : top) e += std::max(0, count(v)-goal[v]);
        while (e) {
            assert(int(deficit.size()) >= D);
            int r = int((e+3LL*width-1)/(3LL*width));
            int total = 0, any = -1;
            for (int v : top) {
                active[v] = count(v) - goal[v] >= r;
                if (active[v]) { total += count(v); any = v; }
            }
            assert(total > 0);
            if (r == 1) {
                drop(assigned[any].back()); ++stats.direct;
                check_state();
            } else {
                assert(i64(D)*total > 2LL*n*(r-1));
                while (!trial(D, e, r, total)) {}
            }
            int after = 0;
            for (int v : top) after += std::max(0, count(v)-goal[v]);
            assert(after < e);
            e = after;
        }
    }

    template<class Matching>
    void finish(Matching& matching) {
        phase(n);
        for (int B = n; B > width; ) {
            B = (B+1)/2;
            phase(B);
        }
        // Keep only the prescribed counts, attach the original occurrence
        // indices and finish the remaining labels by ordinary reflections.
        vector<char> free(n, true);
        vector<int> pending, holes;
        for (int i = 0; i < n; ++i) {
            auto& bin = assigned[matching.x[i]];
            if (bin.empty()) {
                pending.push_back(i);
            } else {
                int p = bin.back(); bin.pop_back();
                free[p] = false;
                matching.owner[sigma[p]] = i;
            }
        }
        for (int p = 0; p < n; ++p) if (free[p]) holes.push_back(p);
        assert(holes.size() == pending.size());
        stats.holes = int(holes.size());
        assert(stats.holes <= stats.opened + stats.direct + 2*width);
        while (pending.size() >= 2) {
            int i = pending.back(); pending.pop_back();
            int t = holes.back(); holes.pop_back();
            int& s = holes.back();
            if (!matching.first_is_shorter(i,s,t)) std::swap(s,t);
            s = matching.insert(i,s,t);
        }
        if (!pending.empty()) matching.finish(pending.back());
    }
};
} // namespace frequent_detail
} // namespace modular
#endif
