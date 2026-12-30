"""Finite exact checks for ordered-binary.tex. Run with assertions enabled.

The literal chain uses actual cyclic permutations and the reflection
operation from check.py. An independent chain uses sorted, unordered
gap records and draws the neighbor only at the merge. We compare the
laws of the records and the traversal cost at every insertion.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from random import Random

from check import Group


def literal_gaps(state, step):
    n = len(state)
    data = {}
    for h, x in enumerate(state):
        if x != -1:
            continue
        a = b = 0
        while state[(h - (a + 1) * step) % n] == 1:
            a += 1
        while state[(h + (b + 1) * step) % n] == 0:
            b += 1
        data[h] = (h % step, a, b)
    return data


def partial_update(records, s, t, x):
    """Update two selected gaps up to, but excluding, the final merge."""
    cs, a, b = records[s]
    ct, c, d = records[t]
    if x == 0:
        length = min(2 * c, 2 * b + 1)
    else:
        length = min(2 * d, 2 * a + 1)
    transfer_s = (1 - 2 * x) * (length // 2)
    transfer_t = -(1 - 2 * x) * ((length + 1) // 2)
    changed = records.copy()
    changed[s] = (cs, a + transfer_s, b - transfer_s)
    changed[t] = (ct, c + transfer_t, d - transfer_t)
    lost = t if length % 2 == 0 else s
    final_bit = x ^ (length % 2)
    assert changed[lost][1 + final_bit] == 0
    return changed, length, lost, final_bit


def merge(records, lost, final_bit, neighbor):
    merged = records.copy()
    c, a, b = merged.pop(lost)
    if neighbor != lost:
        w = a + b + 1
        cn, an, bn = merged[neighbor]
        assert c == cn
        merged[neighbor] = (cn, an + final_bit * w, bn + (1 - final_bit) * w)
    return merged


def literal_transition(state, step, x, records, s, t):
    n = len(state)
    group = Group(n)
    pairs = tuple((i, (i + step * y) % n) for i, y in enumerate(state) if y >= 0)
    parameter = (s + t + step * x) % n
    path = group.back(pairs, parameter, s)
    new_pairs = group.insert(pairs, parameter, s, t, path)
    result = [-1] * n
    for p, q in new_pairs:
        assert (q - p) % n in (0, step)
        result[p] = int(q != p)

    changed, length, lost, final_bit = partial_update(records, s, t, x)
    assert length == len(path)
    neighbor = lost
    while True:
        neighbor = (neighbor + (2 * final_bit - 1) * step) % n
        if neighbor in records:
            break
    expected = merge(changed, lost, final_bit, neighbor)
    shifted = {}
    for i, record in expected.items():
        moved = (i + step * (changed[i][1] - records[i][1])) % n
        shifted[moved] = record
    assert shifted == literal_gaps(result, step)
    return tuple(result), length


def key(records):
    return tuple(sorted(records.values()))


def reduced_law(law, x):
    """Neighbor is uniform on the other records of its own circle."""
    out, cost = defaultdict(Fraction), defaultdict(Fraction)
    for state, probability in law.items():
        records = dict(enumerate(state))
        flow = probability / (len(state) * (len(state) - 1))
        for s, t in permutations(records, 2):
            changed, length, lost, bit = partial_update(records, s, t, x)
            cost[length] += flow
            neighbors = [i for i in records
                         if i != lost and records[i][0] == records[lost][0]] or [lost]
            for neighbor in neighbors:
                result = merge(changed, lost, bit, neighbor)
                out[key(result)] += flow / len(neighbors)
    return out, cost


def exact(n, step):
    law = Counter({(-1,) * n: 1})
    reduced = {key(literal_gaps((-1,) * n, step)): Fraction(1)}
    total, transitions = Fraction(), 0
    for i in range(n - 1):
        next_law, cost = Counter(), Counter()
        for state, count in law.items():
            records = literal_gaps(state, step)
            assert len(records) == n - i
            for s, t in permutations(records, 2):
                new, length = literal_transition(state, step, i % 2, records, s, t)
                next_law[new] += count
                cost[length] += count
                transitions += 1
        scale = sum(next_law.values())
        assert scale == sum(cost.values()) == (n - i) * (n - i - 1) * sum(law.values())
        reduced, reduced_cost = reduced_law(reduced, i % 2)
        assert reduced_cost == {k: Fraction(v, scale) for k, v in cost.items()}
        aggregate = Counter()
        for state, count in next_law.items():
            aggregate[key(literal_gaps(state, step))] += count
        assert reduced == {k: Fraction(v, scale) for k, v in aggregate.items()}
        total += sum(k * v for k, v in reduced_cost.items())
        law = next_law
    return total, transitions


def cyclic_step(records, cycles, s, t, bit):
    changed, length, lost, final = partial_update(records, s, t, bit)
    cycle = cycles[changed[lost][0]]
    pos = cycle.index(lost)
    neighbor = cycle[(pos + 2 * final - 1) % len(cycle)]
    cycle.pop(pos)
    return merge(changed, lost, final, neighbor), lost, length


def bad_pairs(records, cycles, other, other_cycles, pairing):
    def links(orders):
        return {v: (order[i - 1], order[(i + 1) % len(order)])
                for order in orders for i, v in enumerate(order)}
    a, b = links(cycles), links(other_cycles)
    assert set(pairing) == set(records) == set(a)
    assert set(pairing.values()) == set(other) == set(b)
    return {i for i, j in pairing.items()
            if records[i] != other[j] or tuple(pairing[w] for w in a[i]) != b[j]}


def coupling(n, step, rng):
    first = {i: (i % step, 0, 0) for i in range(n)}
    second = first.copy()
    cycles = [list(range(j, n, step)) for j in range(step)]
    other_cycles = [cycle.copy() for cycle in cycles]
    pairing = {i: i for i in range(n)}
    bad = set()
    for i in range(n - 1):
        x = rng.randrange(2)
        s, t = rng.sample(list(first), 2)
        same_draw = i > 0 and rng.random() < 0.97
        u, v = (pairing[s], pairing[t]) if same_draw else rng.sample(list(second), 2)
        first, lost, length = cyclic_step(first, cycles, s, t, x)
        second, other_lost, other_length = cyclic_step(second, other_cycles, u, v, x)
        good = same_draw and not {s, t} & bad
        if good:
            assert length == other_length and pairing[lost] == other_lost
        prev_match = pairing.pop(lost)
        if prev_match != other_lost:
            repair = next(k for k in pairing if pairing[k] == other_lost)
            pairing[repair] = prev_match
        new_bad = bad_pairs(first, cycles, second, other_cycles, pairing)
        assert len(new_bad) <= len(bad) + 10
        if good:
            assert new_bad <= bad
        bad = new_bad


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    for n in range(3, 10):
        for r in range(2, n + 1):
            if n % r == 0:
                value, num = exact(n, n // r)
                count += num
                print(f"n={n}, r={r}, E W = {value} = {float(value):.7f}", flush=True)
    print(f"Compared {count} literal transitions with the gap process")
    rng = Random(29012026)
    for n in (64, 75, 120):
        for step in (j for j in range(1, n) if n % j == 0):
            for _ in range(5):
                coupling(n, step, rng)
    print("Paired-gap coupling checks passed")
