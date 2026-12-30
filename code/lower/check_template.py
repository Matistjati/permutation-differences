"""Finite bookkeeping tests for the template correction in strong/parts.

Run with python3 -B lower/check_template.py. The checks concern each
local transformation, independently of its probabilistic search.
"""
from collections import Counter
from random import Random


def tables(n, binary):
    group = range(n)
    sub = [[a ^ b if binary else (a-b) % n for b in group] for a in group]
    return group, sub


def counts(sub, pi):
    assert len(set(pi.values())) == len(pi)
    return Counter(sub[q][p] for p,q in pi.items())


def segment(sub, pi, path, mode):
    # All local changes prescribed in the three preliminary cases.
    vertices = path + path[:1] if mode == 'cycle' else path
    old = counts(sub, pi)
    out = pi.copy()
    for p in path:
        if p in pi:
            old[sub[out.pop(p)][p]] -= 1
    for p,v in zip(vertices,vertices[1:]):
        assert p not in out
        out[p] = pi[v]
        old[sub[pi[v]][p]] += 1
    assert old == counts(sub, out)
    assert len(out) == len(pi) - int(mode == 'segment')
    if mode != 'segment':
        assert set(pi.values()) == set(out.values())


def batch(sub, pi, h, paths):
    occupied = [p for path in paths for p in path]
    assert len(occupied) == len(set(occupied))
    selected = {sub[h][path[0]] for path in paths}
    assert not selected.intersection(pi.values())
    expected = counts(sub,pi)
    out = pi.copy()
    for path in paths:
        for i in range(1,len(path)):
            p = path[i]
            q = out.pop(p)
            expected[sub[q][p]] -= 1
            expected[sub[q][path[i-1]]] += 1
        for p,v in zip(path[1:],path[2:]):
            out[p] = pi[v]

    # Walk forward from h-z and reverse each reflected path.
    counts(sub,out)
    visited = set()
    for path in paths:
        p = path[0]
        vertices = [p]
        while p in out:
            assert p not in visited
            visited.add(p)
            p = sub[h][out.pop(p)]
            vertices.append(p)
        assert p not in visited
        visited.add(p)
        for u,v in zip(vertices,vertices[1:]):
            assert v not in out
            out[v] = sub[h][u]
    counts(sub,out)
    for path in paths:
        assert path[0] not in out and pi[path[1]] not in out.values()
        out[path[0]] = pi[path[1]]
    assert counts(sub,out) == expected
    assert len(out) == len(pi)
    return len(visited)


def main():
    rng = Random(52347)
    checks = total = simultaneous = 0
    for n,binary in [(7,False),(8,True),(16,True),(19,False),(64,True),(113,False)]:
        group, sub = tables(n,binary)
        for _ in range(1500):
            m = rng.randint(1,n//2)
            free = rng.sample(group,m)
            vacant = rng.sample(group,m)
            src = [p for p in group if p not in free]
            dest = [v for v in group if v not in vacant]
            rng.shuffle(dest)
            pi = dict(zip(src,dest))
            length = rng.randint(2,len(src))
            segment(sub,pi,[rng.choice(free)]+rng.sample(src,length),'free')
            segment(sub,pi,rng.sample(src,length),'cycle')
            segment(sub,pi,rng.sample(src,length),'segment')
            checks += 1

            h = rng.randrange(n)
            starts = [sub[h][z] for z in vacant if sub[h][z] in pi]
            if not starts:
                continue
            r = min(len(starts),len(src)//2)
            starts = rng.sample(starts,r)
            spare = [p for p in src if p not in starts]
            rng.shuffle(spare)
            paths = [[p,spare.pop()] for p in starts]
            while spare and rng.random()<0.95:
                rng.choice(paths).append(spare.pop())
            batch(sub,pi,h,paths)
            total += 1
            simultaneous += int(r>=2)
    print(f"{checks} tests of each local update, {total} batches "
          f"of which {simultaneous} use multiple paths")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
