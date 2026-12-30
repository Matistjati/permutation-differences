"""Independent finite checks for short-pairs.tex, standard library only.

Differences are stored at sources, with -1 for a hole. All pair draws
use sampling without replacement inside each pair. The first sampled
orientation wins a tie. Use ordinary Python with assertions enabled.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import permutations
from random import Random

from check_ordered_binary import key, literal_gaps, merge, partial_update


def arrays(state):
    n = len(state)
    owner = [-1] * n
    holes = []
    for i, x in enumerate(state):
        if x == -1:
            holes.append(i)
            continue
        q = (i + x) % n
        assert owner[q] == -1
        owner[q] = i
    return owner, holes


def arc_list(owner, s, t, x):
    n = len(owner)
    assert s != t
    h = (s + t + x) % n
    path = []
    while True:
        p = owner[(h - s) % n]
        if p == -1:
            return tuple(path)
        path.append(p)
        assert len(path) < n
        s = p


def apply(state, s, t, x, path):
    out = list(state)
    assert out[s] == out[t] == -1
    out[t] = x
    for p in path:
        out[s] = state[p]
        s = p
    if path:
        out[s] = -1
    return tuple(out)


def shorter(owner, s, t, x):
    first = arc_list(owner, s, t, x)
    second = arc_list(owner, t, s, x)
    return (s, t, first) if len(first) <= len(second) else (t, s, second)


def reduced_step(records, s, t, x):
    one = partial_update(records, s, t, x)
    two = partial_update(records, t, s, x)
    return one if one[1] <= two[1] else two


def binary_law(n):
    # Compare literal circle updates and a process with hidden uniform neighbors.
    initial = (-1,) * n
    law = Counter({initial: 1})
    reduced = {key(literal_gaps(initial, 1)): Fraction(1)}
    transitions = 0
    for j in range(n - 1):
        m, x = n - j, j % 2
        updated, cost = Counter(), Counter()
        for state, count in law.items():
            owner, holes = arrays(state)
            for s, t in permutations(holes, 2):
                u, v, path = shorter(owner, s, t, x)
                updated[apply(state, u, v, x, path)] += count
                cost[len(path)] += count
                transitions += 1
        law = updated
        total = sum(law.values())
        observed = Counter()
        for state, count in law.items():
            observed[key(literal_gaps(state, 1))] += count
        check_law, check_cost = defaultdict(Fraction), defaultdict(Fraction)
        for state, probability in reduced.items():
            records = dict(enumerate(state))
            p = probability / (m * (m - 1))
            for s, t in permutations(records, 2):
                changed, length, lost, bit = reduced_step(records, s, t, x)
                check_cost[length] += p
                for neighbor in records:
                    if neighbor == lost:
                        continue
                    result = merge(changed, lost, bit, neighbor)
                    check_law[key(result)] += p / (m - 1)
                    for B in (1, 2, 4, n):
                        before = sum(min(a, b, B) for _, a, b in records.values())
                        after = sum(min(a, b, B) for _, a, b in result.values())
                        gain = after - sum(min(a, b, B) for _, a, b in changed.values())
                        assert gain >= 0 and min(length, 2 * B) + after - before >= gain
        assert check_law == {k: Fraction(c, total) for k, c in observed.items()}
        assert check_cost == {k: Fraction(c, total) for k, c in cost.items()}
        reduced = check_law
    return transitions


def shuffled_mean(n):
    a = (n - 1) // 2
    counts = Counter([1] * a + [0] * (n - 1 - a) + [n - a])
    transitions = 0

    @lru_cache(None)
    def mean(state):
        nonlocal transitions
        owner, holes = arrays(state)
        m = len(holes)
        if m == 1:
            return Fraction(0)
        remaining = counts - Counter(x for x in state if x != -1)
        assert sum(remaining.values()) == m
        out = Counter()
        work = 0
        for x, freq in remaining.items():
            for s, t in permutations(holes, 2):
                u, v, path = shorter(owner, s, t, x)
                out[apply(state, u, v, x, path)] += freq
                work += len(path) * freq
                transitions += 1
        value = sum((weight * mean(z) for z, weight in out.items()), Fraction(work))
        return value / (m * m * (m - 1))

    value = mean((-1,) * n)
    print(f"n={n}, shuffled mean={value} ({float(value):.8f}), "
          f"states={mean.cache_info().currsize}, transitions={transitions}", flush=True)
    mean.cache_clear()
    return transitions


def clean_set(ideal, real):
    n = len(ideal)
    owner, holes = arrays(ideal)
    actual_owner, _ = arrays(real)
    free = [i for i, p in enumerate(owner) if p == -1]
    between = list(zip(free, free[1:] + [free[0] + n]))
    records = literal_gaps(ideal, 1)
    clean, index = set(), {}
    for u, v in between:
        h, = [i % n for i in range(u, v) if ideal[i % n] < 0]
        _, a, b = records[h]
        assert a + b + 1 == v - u and h == (u + a) % n
        for i in range(u, v):
            index[i % n] = h
        if actual_owner[u] == actual_owner[v % n] == -1:
            if all(ideal[i % n] == real[i % n] for i in range(u, v)):
                clean.add(h)
    assert set(holes) == set(records)
    return clean, index


def all_states(n, allow_special):
    states = defaultdict(list)

    def visit(prefix, destinations, available):
        if len(prefix) == n:
            if prefix.count(-1) >= 2:
                states[prefix.count(-1)].append(tuple(prefix))
            return
        visit(prefix + [-1], destinations, available)
        for x in range(n if available else 2):
            q = (len(prefix) + x) % n
            if q not in destinations:
                visit(prefix + [x], destinations | {q}, available and x < 2)

    visit([], set(), allow_special)
    return states


def exhaustive_clean(n):
    real_states = all_states(n, True)
    count = 0
    for m, states in all_states(n, False).items():
        for ideal in states:
            a, _ = arrays(ideal)
            for real in real_states[m]:
                b, _ = arrays(real)
                clean, _ = clean_set(ideal, real)
                for s, t in permutations(clean, 2):
                    for x in (0, 1):
                        path = arc_list(a, s, t, x)
                        assert path == arc_list(b, s, t, x)
                        u = apply(ideal, s, t, x, path)
                        v = apply(real, s, t, x, path)
                        after, _ = clean_set(u, v)
                        assert len(after) >= len(clean) - 1
                        count += 1
    return count


def coupled(n, k, correction, rng):
    labels = [1] * ((n - 1) // 2) + [0] * (n // 2)
    rng.shuffle(labels)
    labels.insert(correction, n - ((n - 1) // 2))
    real = ideal = (-1,) * n
    bad, events, worst = 0, 0, 0
    for j in range(n - 1):
        m = n - j
        x, y = labels[j], labels[j] if j != correction else 0
        a, ha = arrays(ideal)
        b, hb = arrays(real)
        clean, index = clean_set(ideal, real)
        assert bad == m - len(clean)
        ia, ib = [p for p in ha if p not in clean], [p for p in hb if p not in clean]
        rng.shuffle(ib)
        matching = dict(zip(ia, ib))
        matching.update({h: h for h in clean})
        choices = [tuple(rng.sample(ha, 2)) for _ in range(k)]
        ac, bc = [], []
        for s, t in choices:
            ac.append(shorter(a, s, t, y))
            bc.append(shorter(b, matching[s], matching[t], x))
            if s in clean and t in clean and x == y:
                assert ac[-1] == bc[-1]
        sa, ta, pa = min(ac, key=lambda val: len(val[2]))
        sb, tb, pb = min(bc, key=lambda val: len(val[2]))
        exceptional = j == correction or any(s not in clean or t not in clean for s, t in choices)
        runs, current = [], []
        for p in pb:
            if real[p] < 2:
                current.append(p)
            else:
                runs.append(current)
                current = []
        runs.append(current)
        assert len(runs) <= 2
        for seq in runs:
            for part in (seq[::2], seq[1::2]):
                assert all((v - u) % n in (1, n - 1) for u, v in zip(part, part[1:]))
                assert len({index[p] for p in part} & clean) <= 2
        ideal = apply(ideal, sa, ta, y, pa)
        real = apply(real, sb, tb, x, pb)
        fresh, _ = clean_set(ideal, real)
        new_bad = m - 1 - len(fresh)
        if exceptional:
            assert new_bad <= bad + 15
            events += 1
            worst = max(worst, new_bad - bad)
        else:
            assert (sa, ta, pa) == (sb, tb, pb) and new_bad <= bad
        bad = new_bad
    return events, worst


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = sum(binary_law(n) for n in range(3, 10))
    print(f"Compared {count} binary transitions with unexposed-neighbor model", flush=True)
    count = sum(shuffled_mean(n) for n in range(4, 10))
    print(f"Computed shuffled means over {count} literal transitions", flush=True)
    count = sum(exhaustive_clean(n) for n in range(3, 7))
    print(f"Checked {count} paired clean transitions exhaustively", flush=True)
    rng = Random(29122026)
    outcomes = [coupled(n, k, j, rng) for n in (53, 96, 191)
                for k in (1, 2, 4) for j in (0, n // 4, n // 2, 3 * n // 4, n - 2)
                for _ in range(4)]
    print(f"Exceptional transitions in coupled runs={sum(a for a, _ in outcomes)}, "
          f"largest increase={max(b for _, b in outcomes)}")
