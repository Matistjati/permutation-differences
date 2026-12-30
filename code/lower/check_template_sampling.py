"""Finite tests of template3125.tex, including the exact sampling law.

The prescribed states are arbitrary. We test the trajectory search,
the marking distribution and compatibility of the resulting paths.
The excess reduction uses additional hypotheses proved in the paper.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_template import batch, segment, tables


def erase(path):
    stack = []
    for p in path:
        if p in stack:
            stack = stack[:stack.index(p)+1]
        else:
            stack.append(p)
    return stack


def classify(sub, pi, path, targets, r, stats):
    visits = [j for j in range(1,len(path)) if path[j] in targets]
    if not visits:
        return None
    path = path[:visits[-1]+1]
    free = [j for j,p in enumerate(path) if p not in pi]
    if free:
        short = erase(path[free[-1]:])
        assert short[0] not in pi and short[-1] in targets
        segment(sub, pi, short, 'free')
        stats['free'] += 1
        return None
    for j in range(1,len(path)):
        if path[j] in path[:j]:
            i = path.index(path[j])
            cycle = path[i:j]
            if any(p in targets for p in cycle):
                first = next(t for t,p in enumerate(cycle) if p in targets)
                cycle = cycle[first:] + cycle[:first]
                if cycle[0] in cycle[1:]:
                    cycle = cycle[:cycle.index(cycle[0],1)]
                cycle = erase(cycle)
                assert cycle[0] in targets
                segment(sub, pi, cycle, 'cycle')
                stats['cycle'] += 1
                return None
    short = erase(path)
    indices = [j for j in range(1,len(short)) if short[j] in targets]
    assert len(indices) == len(visits)
    if len(indices) >= r:
        piece = short[indices[0]:indices[r-1]+1]
        assert sum(p in targets for p in piece) == r
        segment(sub, pi, piece, 'segment')
        stats['segment'] += 1
        return None
    H = 1 << (len(indices).bit_length()-1)
    short = short[:indices[H-1]+1]
    assert sum(p in targets for p in short[1:]) == H
    assert len(set(short)) == len(short) and all(p in pi for p in short)
    stats['candidate'] += 1
    stats['multiple'] += H >= 2
    return H,len(indices),short


def trial(rng,n,binary,stats):
    group,sub = tables(n,binary)
    m = rng.randint(1,min(3,n//2))
    P = rng.randint(1,3)
    D = rng.randint(2,7)
    r = rng.randint(2,6)
    sigma = rng.sample(group,n)
    inverse = {q:p for p,q in enumerate(sigma)}
    free = set(rng.sample(group,m))
    pi = {p:sigma[p] for p in group if p not in free}
    R = tuple(sigma[p] for p in free)
    B = set(rng.sample(list(pi),rng.randint(1,len(pi))))
    classes = defaultdict(dict)
    for i in range(P):
        labels = rng.choices(group,k=D)
        backward = Counter()
        for j in range(1,D+1):
            for target in B:
                p = target
                for x in reversed(labels[:j]):
                    p = sub[sigma[p]][x]
                backward[p] += 1
                stats['visits'] += 1
        for p0 in group:
            path = [p0]
            for x in labels:
                path.append(inverse[sub[path[-1]][sub[0][x]]])
            assert sum(p in B for p in path[1:]) == backward[p0]
            result = classify(sub,pi,path,B,r,stats)
            if result is not None:
                H,c,short = result
                assert H <= c < 2*H and c == backward[p0]
                classes[H][i,p0] = c,short
    for H,choices in classes.items():
        stats['classes'] += 1
        # Count elementary outcomes of choosing the marked start, its
        # destination, and then the other indices. Compare these counts
        # with the number of eligible destinations at each index vector.
        uniform,weighted = Counter(),Counter()
        for (i,p0),(c,path) in choices.items():
            for j,z in enumerate(R):
                h = sub[p0][sub[0][z]]
                for J in product(range(P),repeat=m-1):
                    I = J[:j] + (i,) + J[j:]
                    uniform[I,h] += 1
                    weighted[I,h] += c
        assert sum(uniform.values()) == m*len(choices)*P**(m-1)
        for I in product(range(P),repeat=m):
            for h in group:
                eligible = [(i,sub[h][z]) for i,z in zip(I,R)
                            if (i,sub[h][z]) in choices]
                count = len(eligible)
                assert uniform[I,h] == count
                mass = sum(choices[pair][0] for pair in eligible)
                assert weighted[I,h] == mass
                assert H*count <= mass <= (2*H-1)*count
                stats['shifts'] += 1
                if count:
                    used = set()
                    indices = set()
                    chosen = []
                    rng.shuffle(eligible)
                    for i,p in eligible:
                        path = choices[i,p][1]
                        if i not in indices and used.isdisjoint(path):
                            chosen.append(path)
                            used.update(path)
                            indices.add(i)
                    assert chosen
                    batch(sub,pi,h,chosen)
                    stats['batches'] += 1
                    stats['simultaneous'] += len(chosen)>1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    stats = Counter()
    rng = Random(260193)
    for n,binary in ((7,False),(8,True),(16,True),(19,False),(32,True)):
        for _ in range(250):
            trial(rng,n,binary,stats)
    print(dict(stats))
