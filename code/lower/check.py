"""Finite checks for the examples and counting arguments in notes.tex.

Only Python's standard library is needed. The proofs do not rely on these
small computations. Run with assertions enabled.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random


class Group:
    """Cyclic residues, or the Klein four group when klein=True."""

    def __init__(self, n, klein=False):
        self.n = n
        self.vertices = tuple(range(n))
        self.klein = klein
        assert not klein or n == 4

    def add(self, a, b):
        return a ^ b if self.klein else (a + b) % self.n

    def sub(self, a, b):
        return a ^ b if self.klein else (a - b) % self.n

    def holes(self, pairs):
        return sorted(set(self.vertices) - {p for p, q in pairs})

    def labels(self, pairs):
        return tuple(self.sub(q, p) for p, q in pairs)

    def back(self, pairs, h, s):
        by_dest = {q: i for i, (p, q) in enumerate(pairs)}
        old = []
        while self.sub(h, s) in by_dest:
            i = by_dest[self.sub(h, s)]
            old.append(i)
            s = pairs[i][0]
            assert len(old) <= len(pairs)
        return old

    def insert(self, pairs, h, s, t, path):
        out = list(pairs)
        for i in path:
            p, q = pairs[i]
            out[i] = self.sub(h, q), self.sub(h, p)
        out.append((t, self.sub(h, s)))
        return tuple(out)

    def undo(self, pairs, h):
        t, q = pairs[-1]
        s = self.sub(h, q)
        assert s != t
        current = list(pairs[:-1])
        by_source = {p: i for i, (p, q) in enumerate(current)}
        v = s
        while v in by_source:
            i = by_source.pop(v)
            p, q = current[i]
            v = self.sub(h, q)
            current[i] = v, self.sub(h, p)
        return tuple(current), s, t


def check_state_law(group):
    n = group.n
    counts = Counter({(): 1})
    mean_total = 0
    for m in range(n, 1, -1):
        next_counts = Counter()
        total, max_count = sum(counts.values()), max(counts.values())
        num_states = (factorial(n) // factorial(m)) ** 2
        assert m * max_count * num_states <= n * total
        sum_cost = 0
        for pairs, count in counts.items():
            holes = group.holes(pairs)
            assert len(holes) == m
            labels = group.labels(pairs)
            for h in group.vertices:
                paths = [group.back(pairs, h, s) for s in holes]
                assert sum(map(len, paths)) <= n - m
                for s, path in zip(holes, paths):
                    for t in holes:
                        if s == t:
                            continue
                        out = group.insert(pairs, h, s, t, path)
                        assert group.undo(out, h) == (pairs, s, t)
                        assert group.labels(out)[:-1] == labels
                        assert len({q for p, q in out}) == len(out)
                        assert len({p for p, q in out}) == len(out)
                        next_counts[out] += count
                        sum_cost += count * len(path)
        assert max(next_counts.values()) <= (n - 1) * max_count
        assert sum(next_counts.values()) == total * n * m * (m - 1)
        mean_total += sum_cost / sum(next_counts.values())
        counts = next_counts

    # Uniform states are independent of the random insertion law.
    for m in range(1, n + 1):
        cyclic, length = Counter(), Counter()
        for p, q in product(permutations(group.vertices, n - m), repeat=2):
            pairs = tuple(zip(p, q))
            lengths = [len(group.back(pairs, 0, s)) for s in group.holes(pairs)]
            cyclic[n - m - sum(lengths)] += 1
            length.update(lengths)
        for z in [cyclic, length]:
            total = sum(z.values())
            for j in range(n + 1):
                tail = sum(v for a, v in z.items() if a >= j)
                assert tail * comb(n, m) == total * comb(n - j, m)

    witnesses = Counter()
    for p, q in product(permutations(group.vertices), repeat=2):
        witnesses[group.labels(zip(p, q))] += 1
    assert len(witnesses) == n ** (n - 1)
    assert min(witnesses.values()) * (n - 1) ** (n - 1) >= factorial(n) * factorial(n - 1)
    name = "Klein" if group.klein else f"C{n}"
    print(f"{name}: all histories checked, E W = {mean_total:.6f}, "
          f"minimum witness count = {min(witnesses.values())}")


def check_sidon(p, b, rng):
    M = 4 * p * p
    n = b * M
    H = [2 * p * i + i * i % p for i in range(1, p)]
    sums = {(i + j) % M for i in H for j in H if i <= j}
    assert len(sums) == len(H) * (len(H) + 1) // 2
    labels = [M] * (p - 1) if b == 2 else [i * M for i in range(1, p)]
    assert sum(labels) % n == 0
    group = Group(n)
    pairs = tuple((v, v) for v in group.vertices if v not in H)
    remaining = set(H)
    rng.shuffle(labels)
    for x in labels[:-1]:
        holes = group.holes(pairs)
        assert {a % M for a in holes} == remaining
        s, t = rng.sample(holes, 2)
        h = (s + t + x) % n
        pairs = group.insert(pairs, h, s, t, group.back(pairs, h, s))
        after = {a % M for a in group.holes(pairs)}
        assert after < remaining and len(remaining - after) == 1
        assert remaining - after <= {s % M, t % M}
        remaining = after
    free = set(group.vertices) - {q for a, q in pairs}
    assert len(free) == 1
    assert (free.pop() - group.holes(pairs)[0]) % n == labels[-1]


def check_linear_repair(n):
    q, k = n // 2, n // 4
    unit = {0, *range(k), *range(q, q + k)}
    holes = [k, q + k]
    old = tuple((v, (v + int(v in unit)) % n) for v in range(n) if v not in holes)
    group = Group(n)
    missing = (q - 2 * k, n - q)
    assert sum(group.labels(old) + missing) == n
    for new in missing:
        h = (sum(holes) + new) % n
        for s in holes:
            assert len(group.back(old, h, s)) >= q - 1
    best = n
    for start in range(n):
        positions = {(start + i) % n for i in range(q)}
        jump = (start + q) % n
        changed = sum((v in positions) != (v in unit) or v == jump for v, _ in old)
        best = min(best, changed)
    assert best == q - 1


def check_repair(K):
    z = [0, -1]
    for i in range(1, K + 1):
        z.append(1 + z[i - 1] - 2 * z[i])
    n = abs(z[-1] - z[-2])
    vertices = {v % n for u in z[:-1] for v in (u, 1 - u)}
    assert len(vertices) == 2 * K + 2
    edges = [(-1, 0, z[1]), (3, 1, 1 - z[1])]
    for i in range(1, K + 1):
        a, b = z[i - 1], 1 - z[i + 1]
        edges += [(2 * z[i], a, b), (2 - 2 * z[i], 1 - a, 1 - b)]
    degree = Counter()
    for total, a, b in edges:
        assert (a + b - total) % n == 0
        degree.update((a % n, b % n))
    assert degree == Counter({v: 2 for v in vertices})
    assert n <= 3 * (1 << (2 * K))


def check_long_paths(m):
    # Check all limiting coordinates without constructing a huge CRT integer.
    # A ratio k(u_i-u_j)/d varies monotonically in 1/P on [0,1].
    A = 6 * (m - 2)
    L = A ** (3 * m)
    powers = [A**i for i in range(m - 1)]
    S = sum(powers)
    slopes = set()
    for i, j in combinations(range(m), 2):
        if j == m - 1:
            C, v = m - 2, S - powers[i]
            k = 1 + C * (L // (3 * powers[i]))
        else:
            C, v = 2, powers[i] + powers[j]
            k = 1 + 2 * (L // (3 * powers[i]) + 2 * (L // (3 * powers[j])))
        assert (k - 1) % C == 0
        slopes.add((2 * (m - 2) // C) * v)
        first = {}
        for z in (0, 1):
            u = [L + z + a for a in powers]
            u.append(-sum(u))
            d = C * (L + z) + v
            assert d == abs(u[i] + u[j])
            for endpoint in (i, j):
                for l in range(m):
                    if l == endpoint:
                        continue
                    quotient, remainder = divmod(k * (u[endpoint] - u[l]), d)
                    assert 5 * min(remainder, d - remainder) > d
                    key = (endpoint, l)
                    if z:
                        assert first[key] == quotient
                    else:
                        first[key] = quotient
    assert len(slopes) == comb(m, 2)


def check_evictions(n, step=1):
    assert n % step == 0 and step < n
    r = n // step

    def gaps(state):
        zeros = {j for j, v in enumerate(state) if v == 0}
        ones = {j for j, v in enumerate(state) if v == 1}
        holes = {j for j, v in enumerate(state) if v == -1}
        if zeros & {(j + step) % n for j in ones}:
            return None
        out = {}
        for h in holes:
            a = b = 0
            while (h - (a + 1) * step) % n in ones:
                a += 1
            while (h + (b + 1) * step) % n in zeros:
                b += 1
            out[h] = (a, b)
        active = {h % step for h in holes}
        assert sum(a + b + 1 for a, b in out.values()) == r * len(active)
        assert {j % step for j in ones} & {j % step for j in zeros} <= active
        return out

    def potential(data):
        return sum(a * b for a, b in data.values())

    def squared_lengths(data):
        full = step - len({h % step for h in data})
        return full * r**2 + sum((a + b + 1) ** 2 for a, b in data.values())

    def length(h, t, state, x):
        a, b = data[h]
        lengths = [2 * b + 1, 2 * a + 1]
        pairs = tuple((i, (i + step * state[i]) % n) for i in range(n) if state[i] != -1)
        result = len(Group(n).back(pairs, (h + t + step * x) % n, h))
        assert result <= lengths[x] <= 2 * r - 1
        return result

    checked = 0
    for state in product((-1, 0, 1), repeat=n):
        if state.count(-1) < 2:
            continue
        data = gaps(state)
        if data is None or len(data) < 2:
            continue
        checked += 1
        for x in (0, 1):
            s = 2 * x - 1
            for h, (a, b) in data.items():
                out = list(state)
                out[h] = x
                fail = out[(h + step * s) % n] == 1 - x
                if fail:
                    out[(h + step * s) % n] = -1
                after = gaps(out)
                gain = potential(after) - potential(data)
                bonus = squared_lengths(after) - squared_lengths(data)
                assert bonus >= 0 and bonus % 2 == 0
                closure = not any((t - h) % step == 0 for t in after)
                assert gain <= s * (b - a) - 1 + bonus // 2 + r * closure
                if closure:
                    assert not fail and gain == 0 and bonus == 0
                if fail:
                    assert gain == s * (b - a) - 1
                    assert bonus == 0
                for t in data:
                    if t == h:
                        continue
                    L = length(t, h, state, x)
                    assert (L > 0) == fail
                    if len(data) == 2 and fail:
                        new_hole = (h + step * s) % n
                        old = length(h, t, state, x)
                        pairs = tuple((i, (i + step * out[i]) % n)
                                      for i in range(n) if out[i] != -1)
                        j = (new_hole + t + step * (1 - x)) % n
                        assert len(Group(n).back(pairs, j, new_hole)) == L - 1
                        assert len(Group(n).back(pairs, j, t)) == old + 1
    return checked


def check_alternating_sums(n):
    assert n >= 4 and n % 2 == 0
    count = 0
    for word in product((1, -1), repeat=n):
        if sum(word):
            continue
        dest = [(word[i] - i) % n for i in range(n)]
        if len(set(dest)) < n:
            continue
        count += 1
        v, seen = 0, set()
        for _ in range(n):
            seen.add(v)
            v = dest[v]
        assert len(seen) == n and v == 0
    assert count == 2


def check_encodings(n):
    involutions, cycles = set(), set()
    for rest in permutations(range(2, n)):
        phi = (0, 1, *rest)
        inv = [phi.index(i) for i in range(n)]
        involutions.add(tuple(phi[(1 - i) % n] for i in inv))
        cycles.add(tuple(phi[(1 + i) % n] for i in inv))
    u = n - 2
    k = u // 2
    assert len(involutions) == factorial(u) // (2**k * factorial(k))
    assert len(cycles) == factorial(u)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(2, 6):
        check_state_law(Group(n))
    check_state_law(Group(4, klein=True))
    print("Binary eviction states checked:",
          sum(check_evictions(n, step) for n in range(3, 9)
              for step in range(1, n) if n % step == 0))
    for n in range(2, 10):
        check_encodings(n)
    for n in range(4, 17, 2):
        check_alternating_sums(n)
    print("Oracle counts verified through n=9 and alternating cycles through n=16")
    rng = Random(20261229)
    for p in (3, 5, 7, 11):
        for b in (2, p):
            for _ in range(5):
                check_sidon(p, b, rng)
    print("Sidon projections and 40 completion runs verified")
    for n in range(4, 201):
        check_linear_repair(n)
    print("Sharp two-hole repairs verified for every n=4 through n=200")
    for k in range(1, 101):
        check_repair(k)
    print("Logarithmic repairs verified through K=100")
    for m in (26, 27, 38, 51):
        check_long_paths(m)
    print("Coordinate separation checked for m=26,27,38,51")


if __name__ == "__main__":
    main()
