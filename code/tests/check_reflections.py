#!/usr/bin/env python3
"""Check the two-reflection exchange against explicit partial permutations.

A walk is specified by its old source vertices, allowing arbitrary labels.
The final label is forced by its chosen partner and the common shift.
"""
from collections import Counter
import itertools
from random import Random


def components(G, P, h, sub):
    out = {s: sub(h, y) for s, y in P.items()}
    roots = set(G).difference(out.values())
    paths = {}
    owners = {}
    for a in roots:
        path = [a]
        while path[-1] in out:
            path.append(out[path[-1]])
            assert len(path) <= len(G)
        for u in path:
            assert u not in owners
            owners[u] = a
        paths[a] = path
    assert {p[-1] for p in paths.values()} == set(G).difference(P)
    return paths, owners


def flip(P, h, path, sub):
    old = Counter(sub(P[u], u) for u in path[:-1])
    for u in path[:-1]:
        del P[u]
    for v, u in zip(path[1:], path):
        assert v not in P
        P[v] = sub(h, u)
    assert len(set(P.values())) == len(P)
    assert old == Counter(sub(P[u], u) for u in path[1:])


def run(G, P, h, walks, k, sub, stats):
    flat = [v for path, _ in walks for v in path]
    assert len(set(flat)) == len(flat)
    partners = {s for _, s in walks}
    assert len(partners) == len(walks)
    paths, comp = components(G, P, h, sub)
    for path, s in walks:
        assert path[0] in paths and s not in P
        assert all(p in P for p in path[1:])
        assert all(v not in comp or paths[comp[v]][-1] not in partners for v in path)

    def verify():
        assert len(Q) == len(set(Q.values()))
        assert Counter(sub(y, x) for x, y in Q.items()) == goal

    Q = P.copy()
    goal = Counter(sub(y, x) for x, y in Q.items())
    # Remove intermediate edges.
    for path, _ in walks:
        for v in path[1:]:
            goal.subtract([sub(Q.pop(v), v)])
    verify()
    for path, _ in walks:
        for u, v in zip(path[1:], path[2:]):
            assert u not in Q
            Q[u] = P[v]
            goal.update([sub(P[v], u)])
    verify()
    roots, _ = components(G, Q, h, sub)
    for path, _ in walks:
        flip(Q, h, roots[path[0]], sub)
    for path, _ in walks:
        assert path[0] not in Q
        if len(path) > 1:
            Q[path[0]] = P[path[1]]
            goal.update([sub(P[path[1]], path[0])])
    verify()
    parts, ends = components(G, Q, h, sub)
    used = set()
    take = []
    for path, s in walks:
        root = ends[path[-1]]
        whole = parts[root]
        assert path[-1] in {whole[0], whole[-1]}
        assert ends[s] != root and s not in Q
        assert parts[ends[s]] == paths[comp[s]]
        if root in used:
            continue
        take.append((path[-1], s))
        used.add(root)
        if path[-1] != whole[-1]:
            flip(Q, h, whole, sub)
            stats["changed orientation"] += 1
    assert 2 * len(take) >= len(walks)
    assert len(Q) == len(P)
    assert all(v not in Q and s not in Q for v, s in take)
    verify()
    last, index = components(G, Q, k, sub)
    for v, s in take:
        flip(Q, k, last[index[s]], sub)
        assert v not in Q
        Q[v] = sub(k, s)
        goal.update([sub(sub(k, s), v)])
    verify()
    assert len(Q) == len(P) + len(take)
    stats["batches"] += 1
    stats["multiple walks"] += len(walks) > 1
    stats["same component losses"] += len(walks) - len(take)
    stats["placements"] += len(take)
    stats["occupied start"] += sum(path[0] in P for path, _ in walks)
    stats["no intermediate step"] += sum(len(path) == 1 for path, _ in walks)


def exhaustive(stats):
    # All individual simple walks on all partial permutations through order 5.
    # By translating the destinations, normalise h=0. The final insertion
    # itself is tested at each possible shift.
    for n in range(2, 6):
        G = range(n)
        def sub(x, y):
            return (x-y) % n
        for size in range(n-1):
            for domain in itertools.combinations(G, size):
                for image in itertools.permutations(G, size):
                    P = dict(zip(domain, image))
                    parts, comp = components(G, P, 0, sub)
                    for t in parts:
                        choices = sorted(set(domain) - {t})
                        for r in range(len(choices)+1):
                            for rest in itertools.permutations(choices, r):
                                path = (t,) + rest
                                marks = {parts[comp[v]][-1] for v in path if v in comp}
                                for partner in set(G).difference(P, marks):
                                    for k in G:
                                        run(G, P, 0, [(path, partner)], k, sub, stats)


def random_batches(stats):
    rng = Random(2990468)
    for n, binary in [(11, False), (20, False), (59, False),
                      (8, True), (16, True), (64, True)]:
        def sub(x, y):
            return x ^ y if binary else (x-y) % n
        G = range(n)
        for _ in range(6000):
            p = rng.randint(1, n-2)
            P = dict(zip(rng.sample(G, p), rng.sample(G, p)))
            h, k = rng.randrange(n), rng.randrange(n)
            parts, comp = components(G, P, h, sub)
            a = rng.randint(1, min(len(parts)//2, 8))
            starts = rng.sample(sorted(parts), a)
            free_roots = sorted(set(parts).difference(starts))
            protect = rng.sample(free_roots, a)
            partners = [parts[t][-1] for t in protect]
            allowed = [x for x in P if x not in starts and comp.get(x) not in protect]
            rng.shuffle(allowed)
            walks = []
            for t, s in zip(starts, partners):
                size = min(len(allowed), rng.randint(0, 7))
                walks.append(([t] + [allowed.pop() for _ in range(size)], s))
            run(G, P, h, walks, k, sub, stats)


if __name__ == "__main__":
    counts = Counter()
    exhaustive(counts)
    print("All single walks through n=5 with reflected shift zero", dict(counts))
    counts.clear()
    random_batches(counts)
    print("Random cyclic and binary groups", dict(counts))
    assert counts["same component losses"] and counts["changed orientation"]

