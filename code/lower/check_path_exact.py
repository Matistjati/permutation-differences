"""Finite tests of the exact-size cyclic example, including prime orders.

Each test writes every prescribed source and destination of the partial
bijection, with an assertion before each write. Unspecified entries can
be filled by any bijection of the two complements. No tested walk ever
uses one of them. Peak storage is about 210 MB. Standard library only.
"""
from array import array
from itertools import permutations
from math import gcd, isqrt


def next_prime(n):
    k = n + 1
    while any(k % d == 0 for d in range(2, isqrt(k) + 1)):
        k += 1
    return k


def inverse(word):
    return [({"twice": "half", "half": "twice"}.get(op, op), v)
            for op, v in reversed(word)]


def commutator(a, b):
    # Chronological order for the product aba^(-1)b^(-1).
    return inverse(b) + inverse(a) + b + a


def program():
    seq = [("pair", 0)]
    for i in [1, 3]:
        a = [("A", i)]
        b = [("B", i)]
        c = [("twice", 0), ("C", i), ("half", 0)]
        seq.extend(commutator(commutator(a, b), c))
    seq.extend([("cycles", 0), ("pair", 0)])
    pairs, fixed = [], []
    for op, i in seq:
        if op in ("pair", "B", "C"):
            pairs.append((op, i))
            fixed.append([])
        else:
            fixed[-1].append((op, i))
    assert len(pairs) == 14 and pairs[-1] == ("pair", 0) and not fixed[-1]
    return pairs, fixed


def swap(value, a, b):
    return a + b - value if value in (a, b) else value


def input_values(m, d):
    values = [0] if d % 2 else []
    values.extend(x for i in range(1, d // 2 + 1) for x in (i, -i))
    if d % 2:
        values.extend([0] * (m - d))
    else:
        values.extend([1, -1] * ((m - d) // 2))
        if m % 2:
            values.append(1)
    assert len(values) == m and len(set(values)) == d
    assert sum(values) == int(m % 2 == 1 and d % 2 == 0)
    return values


def run(a, b, t, m, d):
    assert a >= 2 and 2 <= m <= a * b and 1 <= d <= min(m, b * t)
    p = next_prime(a)
    k = b * t
    P = 4 * p * p + 1
    while gcd(t, ((5 * P - 3 * a) // 2 + 2) * ((5 * P - 3 * a + 1) // 2 + 2)) != 1:
        P += 2
    assert P <= 18 * a * a
    U = {2 * p * i + i * i % p for i in range(1, a + 1)}
    assert len({i + j for i in U for j in U}) == a * (a + 1) // 2
    cplus = (5 * P - 3 * a) // 2
    cminus = 5 * P - 3 * a - cplus
    plus = [(y, 1) for y in sorted(U)]
    minus = [(y, 3) for y in sorted(U)]
    for y in range(P):
        if y not in U:
            for j in range(5):
                (plus if len(plus) < cplus else minus).append((y, j))
    assert len(minus) == cminus
    cycles = {}
    for cycle in [plus, minus]:
        cycles.update(zip(cycle, cycle[1:] + cycle[:1]))
    pairs, fixed = program()

    def tag(i, u, v):
        op, index = pairs[i]
        if op == "B" and u % P in U:
            v = swap(v, -index % 5, (-index - 1) % 5)
        if op == "C" and ((u % P <= P // 2) == (index == 1)):
            v = swap(v, 0, -index % 5)
        return v

    def transform(i, y, j, z):
        for op, index in fixed[i]:
            if op == "A":
                if y in U:
                    j = swap(j, 0, index)
            elif op == "twice":
                y = 2 * y % P
            elif op == "half":
                y = (y + P * (y % 2)) // 2
            else:
                assert op == "cycles"
                y, j = cycles.get((y, j), (y, j))
        if i == 12:
            z = (z + 1) % k
        return y, j, z

    R, D = 4 * P, 64 * P * k
    n = next_prime(512 * D)
    values = input_values(m, d)
    eta = sum(values)
    types = (-3, -1, 1, 2)
    type_list = ([-3, 1, 2] if m % 2 else []) + [-1, 1] * ((m - 3 * (m % 2)) // 2)
    points = [(y, z) for z in range(0, k, t) for y in sorted(U)][:m]
    assigned_type = dict(zip(points, type_list))
    assert sum(assigned_type.values()) == 0 and len(assigned_type) == m

    def kind(i, y, j, z):
        if i != 13:
            return 0
        return assigned_type.get((y, z), 1) if j == 0 else 1

    def correction(eps):
        return eta if eps == -3 else 0

    C = {(0, 0, 0): 0}
    J = {(13, 0, eps): -eps for eps in types}
    indices = [(i, j, eps) for i in range(14) for j in range(5)
               for eps in (types if i == 13 else [0])]
    fresh = iter(range(4, 181))
    for table in [C, J]:
        for key in indices:
            if key not in table:
                table[key] = next(fresh)
    assert len(set(C.values()) | set(J.values())) == 170

    def even(i, y, j, z):
        return (D * C[i, j, kind(i, y, j, z)] + y + R * z) % n

    owner = array('i', [-2]) * n
    occupied = bytearray(n)

    def prescribe(q, s):
        q, s = q % n, s % n
        assert owner[q] == -2 and not occupied[s]
        owner[q] = s
        occupied[s] = 1

    writes = 0
    for i, j, eps in indices:
        for u in range(-P, P + 1):
            v = tag(i, u, -j % 5)
            entry = -D * C[i, j, eps] + u
            exit_ = D * J[i, v, eps] + u - R * correction(eps)
            for w in range(-2 * k, 3 * k + 1):
                prescribe(entry + R * w, exit_ + R * w)
                writes += 1
    for i in range(14):
        for y in range(P):
            for j in range(5):
                for z in range(k):
                    eps = kind(i, y, j, z)
                    q = -D * J[i, -j % 5, eps] + y + R * (z + correction(eps))
                    s = even((i + 1) % 14, *transform(i, y, j, z))
                    prescribe(q, s)
                    writes += 1
    assert sum(occupied) == writes
    unused = []
    for y, z in points:
        eps = assigned_type[y, z]
        q = (D * eps + y + R * (z + correction(eps))) % n
        assert owner[q] == y + R * z
        owner[q] = -1
        unused.append(q)
    assert (sum(unused) - sum(y + R * z for y, z in points) - R * eta) % n == 0

    shortest = n
    paths = 0
    for (s, v), (u, w) in permutations(points, 2):
        for x in sorted(set(values)):
            parameter = (s + u + R * (v + w + x)) % n
            current = s + R * v
            steps = 0
            while True:
                current = owner[(parameter - current) % n]
                assert current != -2
                if current == -1:
                    break
                steps += 1
                assert steps < n
            sign_plus = (u - s) % P <= P // 2
            period = (cplus if sign_plus else cminus) + 2
            assert (steps + 1) % (28 * t * period) == 0
            shortest = min(shortest, steps)
            paths += 1
    assert paths == m * (m - 1) * d
    print(f"n={n} prime, m={m}, d={d}, a={a}, b={b}, t={t}, "
          f"writes={writes}, paths={paths}, shortest={shortest}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for args in [(2, 2, 1, 3, 1), (2, 2, 1, 3, 2), (3, 2, 1, 5, 2),
                 (2, 1, 11, 2, 2), (3, 1, 11, 3, 3), (2, 2, 11, 4, 4),
                 (2, 3, 11, 5, 4)]:
        run(*args)
