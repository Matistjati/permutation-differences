"""Finite tests of walk-phases.tex, two-reflections.tex and streaming.tex.

Run from the root with python3 -B lower/check_bounds.py.
The finite tests address identities in the proofs and examples. They do
not enumerate all algorithms or establish any asymptotic lower bound.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from random import Random


def potential(stats):
    for K in (2, 4, 8):
        for k in (2, 4, 8, 16):
            for a in range(1, k):
                c = K * k
                scale = c * (k - a)
                f = [min(scale, max((r + a) * (k - a), (k - r) * c)) for r in range(c)]
                assert f[k] == (k + a) * (k - a)
                for x in range(c):
                    assert min(x, c - x) > a or f[x] == scale
                    assert abs(f[x] - f[x - 1]) <= c
                for r, t in product(range(c), repeat=2):
                    for z in range(-a, a + 1):
                        assert f[(r + t + z) % c] <= f[r] + f[t]
                    stats["periodic inequalities"] += 2 * a + 1


def examples(stats):
    for m, p in ((4, 5), (8, 11), (16, 17), (32, 37), (64, 67)):
        M = 4 * p * p
        A = [2 * p * i + (i * i) % p for i in range(1, m + 1)]
        assert (
            len({(x + y) % M for x, y in combinations_with_replacement(A, 2)})
            == m * (m + 1) // 2
        )
        for exponent in range(1, m.bit_length()):
            for k in (2, 4, 8, 16):
                for s in (1, m + 1):
                    c = (1 << exponent) * k
                    n = M * c * s
                    # Identity edges outside the chains have zero displacement.
                    chain = [j * s for j in range(k + 1)]
                    assert len(set(chain)) == k + 1 and chain[-1] < c * s
                    total = m * k * M * s
                    new = [0] * m if s == 1 else [M * c * j for j in range(1, m + 1)]
                    assert (total + sum(new)) % n == 0
                    assert gcd(s, c) == 1
                    assert s == 1 or (0 not in new and len(set(new)) == m)
                    stats["instances"] += 1


def batch(M, fresh, h, ell, spent, rng, stats):
    def representative(u):
        return min(u, (h - u) % M)

    occupied = Counter(map(representative, fresh))
    assert sum(v >= 2 for v in occupied.values()) <= 1
    edges = set()
    for x, y in combinations(occupied, 2):
        choices = product((x, h - x), (y, h - y))
        if any((u + v) % M == ell for u, v in choices):
            edges.add((x, y))
    assert len(edges) <= 3
    stats["orbit cases"] += 1
    stats["three orbit pairs"] += len(edges) == 3

    # Spent tokens are placed off the positions of the fresh tokens.
    others = [u for u in range(M) if u not in fresh]
    tokens = fresh + tuple(rng.choices(others, k=spent))
    pairs = []
    for i, j in combinations(range(len(tokens)), 2):
        u, v = tokens[i], tokens[j]
        if (
            (u + v - ell) % M == 0
            or (v - u - ell + h) % M == 0
            or (u - v - ell + h) % M == 0
        ):
            pairs.append((i, j))
    rng.shuffle(pairs)
    hit, active = set(), set()
    for i, j in pairs:
        if hit.isdisjoint([i, j]):
            hit.update([i, j])
            active.update([representative(tokens[i]), representative(tokens[j])])
    gain = len(hit) // 2
    assert gain <= spent + 2
    assert sum(occupied[x] for x in active) <= gain + 4
    stats["nonempty batches"] += bool(gain)
    stats["gains"] += gain


def orbit_checks(stats):
    rng = Random(222013)
    for M, k in ((11, 3), (13, 4), (17, 4), (21, 5)):
        A = next(
            S
            for S in combinations(range(M), k)
            if len({(a + b) % M for a, b in combinations_with_replacement(S, 2)})
            == k * (k + 1) // 2
        )
        for h, ell in product(range(M), repeat=2):
            for size in range(1, len(A) + 1):
                for fresh in combinations(A, size):
                    batch(M, fresh, h, ell, rng.randrange(10), rng, stats)
    M = 127
    A = (0, 1, 3, 7, 15, 31, 63)
    assert (
        len({(a + b) % M for a, b in combinations_with_replacement(A, 2)})
        == len(A) * (len(A) + 1) // 2
    )
    for _ in range(10_000):
        batch(M, A, rng.randrange(M), rng.randrange(M), rng.randrange(30), rng, stats)


def streaming(stats):
    # Check the averaging identity and its universal-commitment consequence.
    for n in range(2, 10):
        for k in range(n):
            for P, Q in product(combinations(range(n), k), repeat=2):
                counts = [len(set(P) & {(q - z) % n for q in Q}) for z in range(n)]
                assert sum(counts) == k * k
                need = max(k, 2 * k - min(counts) - 1)
                if need < n:
                    assert (n - k) ** 2 >= n * (n - need - 1)
                stats["prefix pairs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    stats = Counter()
    potential(stats)
    examples(stats)
    orbit_checks(stats)
    streaming(stats)
    print(dict(stats))
