"""Finite permutation and path tests for the binary one-step construction.

Assertions enabled. No dependencies outside the standard library.
The array owner stores all fixed permutations of the 64-layer example.
"""
from array import array
from functools import reduce
from itertools import permutations
from operator import xor


def power_above(x):
    return 1 << (x - 1).bit_length()


def mul(x, y, degree):
    # Residue field of the chosen irreducible polynomial.
    polynomial = {1: 3, 2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131}[degree]
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x >> degree:
            x ^= polynomial
    return z


def cube(x, degree):
    return mul(x, mul(x, x, degree), degree)


def swap(value, a, b):
    return a + b - value if value in (a, b) else value


def commutator(a, b):
    # Execution order for [a,b]=aba^{-1}b^{-1} with involutive letters.
    return b[::-1] + a[::-1] + b + a


def program():
    c = "DRCRD"
    test = commutator(commutator("A", "RBR"), c)
    conjugator = "FSRSR"
    seq = test + "M" + conjugator + "P" + conjugator[::-1]
    seq = "R" * 16 + seq.replace("R", "URVRW") + "R" * 14 + "+" + "RR"
    assert seq.startswith("R")
    operations = seq.split("R")[1:]
    assert len(operations) == 64 and operations[-1] == ""
    return operations


def run(r, blocks, d, K, dual=False):
    a = 1 << r
    q = 1 << sum(blocks)
    k = len(blocks)
    assert 1 <= d <= min(k * K, q // 2) and K == power_above(K)
    assert all(r <= degree < 2 * r for degree in blocks)
    assert not dual or blocks == [r] * 4
    systems = 1 + dual
    tests = [(basis, i, shift, lt)
             for basis in range(systems)
             for i, size in enumerate(blocks)
             for shift in (0, size - r)
             for lt in (True, False)]
    tags = power_above(3 * len(tests))
    n = q * a * tags * K * 64
    degree = sum(blocks) + r
    def inv(x):
        return next(v for v in range(a * q) if mul(x, v, degree) == 1)

    scaling = {"U": mul(3, inv(2), degree), "V": 2, "W": inv(3)}
    tables = {letter: [mul(z, x, degree) for x in range(a * q)]
              for letter, z in scaling.items()}

    def split(v, basis):
        pieces = []
        for degree in blocks:
            pieces.append(v % (1 << degree))
            v >>= degree
        if basis:
            assert len(pieces) == 4
            # The orthogonal change I+J on four coordinates.
            z = reduce(xor, pieces)
            pieces = [z ^ x for x in pieces]
        return pieces

    coordinates = [[split(v, basis) for v in range(q)] for basis in range(systems)]
    cubes = [[[cube(x, h) for x, h in zip(pieces, blocks)]
              for pieces in table] for table in coordinates]
    f = [reduce(xor, values) % a for values in cubes[0]]
    if dual:
        assert all(f[v] == reduce(xor, cubes[1][v]) % a for v in range(q))

    def projection(test, v):
        basis, i, shift, _ = tests[test]
        return coordinates[basis][v][i] >> shift & (a - 1)

    cycles = {}
    for test, (basis, i, _, _) in enumerate(tests):
        partition = {}
        for v in range(q):
            parts = coordinates[basis][v]
            for y in range(a):
                key = (tuple(parts[:i] + parts[i + 1:]), y % (1 << (blocks[i] - r)))
                partition.setdefault(key, []).append((v, y))
        assert len(partition) == q // a
        for group in partition.values():
            assert len(group) == a * a
            for index, (v, y) in enumerate(group):
                cycles[test, v, y] = group[(index + 1) % len(group)]

    def transform(word, v, y, tag, z):
        test, slot = divmod(tag, 3)
        for op in word:
            if op in tables:
                v, y = divmod(tables[op][v * a + y], a)
                continue
            if test >= len(tests):
                continue
            basis, i, _, lt = tests[test]
            if op == "A" and y == f[v]:
                slot = swap(slot, 0, 1)
            if op == "B" and y == f[v]:
                slot = swap(slot, 1, 2)
            if op == "D":
                y ^= projection(test, v)
            if op == "C":
                left, right = y ^ f[v], projection(test, v)
                if (left < right if lt else left > right):
                    slot = swap(slot, 0, 1)
            if op == "M" and y == f[v] and slot == 0:
                test = (test + 1) % len(tests)
            if op == "F":
                y ^= f[v]
            if op == "S":
                y ^= cubes[basis][v][i] >> r
            if op == "P" and slot == 1:
                v, y = cycles[test, v, y]
            if op == "+" and y == f[v] and test == slot == 0:
                z = (z + 1) % K
        return v, y, test * 3 + slot, z

    def encode(v, y, tag, z, layer):
        return (((v * a + y) * tags + tag) * K + z) * 64 + layer

    owner = array('i', [-1]) * n
    occupied = bytearray(n)
    for layer, word in enumerate(program()):
        for v in range(q):
            for y in range(a):
                for tag in range(tags):
                    for z in range(K):
                        destination = encode(v, y, tag, z, layer)
                        source = encode(*transform(word, v, y, tag, z), (layer + 1) % 64)
                        assert owner[destination] == -1 and not occupied[source]
                        owner[destination] = source
                        occupied[source] = 1
    assert min(occupied) == 1

    holes = [encode(v, f[v], 0, 0, 0) for v in range(q)]
    unused = [s ^ 63 for s in holes]
    values = [encode(0, 0, (i // K) ^ (tags - 1), i % K, 0) for i in range(d)]
    labels = values * 2 + [values[0]] * (q - 2 * d)
    assert len(set(labels)) == d and reduce(xor, holes + unused + labels) == 0
    for s, dest in zip(holes, unused):
        assert owner[dest] == s
        owner[dest] = -1

    total = 0
    shortest = n
    for v, w in permutations(range(q), 2):
        activations = 0
        for test, (_, _, _, lt) in enumerate(tests):
            left, right = projection(test, v), projection(test, w)
            activations += left < right if lt else left > right
        assert activations
        expected = 64 * K * (len(tests) + activations * (a * a + 1)) - 1
        for x in values:
            h = holes[v] ^ holes[w] ^ x
            current = holes[v]
            length = 0
            while True:
                current = owner[h ^ current]
                if current == -1:
                    break
                length += 1
                assert length < n
            assert length == expected
            shortest = min(shortest, length)
            total += length
    print(f"n={n}, m={q}, d={d}, a={a}, blocks={blocks}, dual={dual}, "
          f"paths={d * q * (q - 1)}, arcs={total}, min={shortest}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run(2, [2], 2, 2)
    run(2, [3], 3, 4)
    run(2, [2, 2], 2, 1)
    run(2, [2, 3], 4, 2)
    run(1, [1, 1, 1, 1], 3, 1, dual=True)
