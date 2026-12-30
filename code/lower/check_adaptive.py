"""Finite tests for short-adaptive.tex, standard library only.

Run with python3 -B lower/check_adaptive.py. Check exceptional boundary
updates, ordinary transitions on named gaps, and uniform conditional
cyclic order under an adaptive sequence of neighbor exposures and edits.
"""
from collections import Counter, defaultdict
from itertools import permutations
from math import factorial
from random import Random

from check_short_pairs import apply, arc_list, arrays
from check_ordered_binary import literal_gaps, merge, partial_update


def assignments(n, r):
    # All partial bijections with at least two holes and <=r special edges.
    def visit(prefix, taken, left):
        if len(prefix) == n:
            if prefix.count(-1) >= 2:
                yield tuple(prefix)
            return
        yield from visit(prefix + [-1], taken, left)
        for x in range(n if left else 2):
            q = (len(prefix)+x) % n
            if q not in taken:
                yield from visit(prefix + [x], taken | {q}, left-int(x>=2))
    yield from visit([], set(), r)


def view(state):
    n = len(state)
    binary = tuple(x if x < 2 else -1 for x in state)
    owner, holes = arrays(binary)
    records = literal_gaps(binary, 1)
    names = {p: (p-a) % n for p, (_,a,b) in records.items()}
    assert set(names.values()) == {v for v,x in enumerate(owner) if x < 0}
    named = {names[p]: rec for p,rec in records.items()}
    marks = {names[p]: ((p+x) % n, x)
             for p,x in enumerate(state) if x >= 2}
    positions = {}
    touches = set()
    boundaries = {q for q,x in marks.values()}
    for p,(_,a,b) in records.items():
        end = (p+b+1) % n
        assert end in named
        if names[p] in boundaries or end in boundaries:
            touches.add(p)
        for z in range(p-a,p+b+1):
            positions[z % n] = names[p]
    assert len(positions) == n
    return named, names, marks, touches, positions


def check_transition(state, owner, context, s, t, x):
    n = len(state)
    named, names, marks, touches, position = context
    r = len(marks) + int(x >= 2)
    path = arc_list(owner, s, t, x)
    word = [state[p] for p in path]
    assert all(a != b for a,b in zip(word, word[1:]))
    assert all((w-u-state[v]+state[w]) % n == 0
               for u,v,w in zip(path,path[1:],path[2:]))
    runs = [[]]
    for p in path:
        if state[p] >= 2:
            runs.append([])
        else:
            runs[-1].append(p)
    assert len(runs) <= r+1
    for run in runs:
        for part in (run[::2], run[1::2]):
            assert len({position[p] for p in part}) <= 2
    new = apply(state, s, t, x, path)
    new_named, _, new_marks, _, _ = view(new)
    deleted = named.keys() - new_named.keys()
    inserted = new_named.keys() - named.keys()
    edited = {p for p in named if named[p] != new_named.get(p)}
    assert len(deleted) <= r+1 and len(inserted) <= r
    assert len(edited) <= 8*r+12
    for cap in (1,3,n):
        def phi(data):
            total = 0
            for _,a,b in data.values():
                w = a+b+1
                total += w*w - max(0,w-cap)**2
            return total
        assert phi(new_named) - phi(named) <= (r+1)*cap**2

    ordinary = x < 2 and s not in touches and t not in touches
    if ordinary:
        changed, length, lost, bit = partial_update(named,names[s],names[t],x)
        assert length == len(path)
        assert word == [x ^ 1 ^ (j%2) for j in range(length)]
        sequence = sorted(named)
        i = sequence.index(lost)
        neighbor = sequence[(i+2*bit-1) % len(named)]
        expected = merge(changed, lost, bit, neighbor)
        after_marks = marks.copy()
        if bit:
            expected[lost] = expected.pop(neighbor)
            if neighbor in marks:
                after_marks[lost] = after_marks.pop(neighbor)
        assert expected == new_named
        assert after_marks == new_marks
    return new, int(ordinary), len(edited)


def exhaustive(n):
    count = ordinary = 0
    for state in assignments(n,2):
        owner, holes = arrays(state)
        context = view(state)
        options = range(n if len(context[2]) < 2 else 2)
        for s,t in permutations(holes,2):
            for x in options:
                _, bit, _ = check_transition(state, owner, context, s,t,x)
                count += 1
                ordinary += bit
    return count, ordinary


def random_runs():
    rng = Random(812002)
    worst = checks = 0
    for n in (41,85,192):
        for r in (1,2,4,8):
            for _ in range(10):
                state = (-1,)*n
                labels = ([rng.randrange(2) for _ in range(n-r)]
                          + [rng.randrange(2,n) for _ in range(r)])
                rng.shuffle(labels)
                for x in labels[:-1]:
                    owner,holes = arrays(state)
                    s,t = rng.sample(holes,2)
                    state, _, edited = check_transition(
                        state, owner, view(state), s,t,x)
                    worst = max(worst, edited)
                    checks += 1
    return checks, worst


def check_block_exposure(n):
    # Compare every possible initial order under the same scripted edits.
    # Given the names obtained in queries, every remaining order of the
    # exposed blocks must have exactly the same number of preimages.
    outcomes = defaultdict(Counter)
    for rest in permutations(range(1,n)):
        blocks = [(0,)] + [(x,) for x in rest]

        def at(x):
            return next(i for i,block in enumerate(blocks) if x in block)

        def right(x):
            i = at(x)
            j = blocks[i].index(x)
            if j+1 < len(blocks[i]):
                return blocks[i][j+1]
            k = (i+1) % len(blocks)
            nxt = blocks[k][0]
            blocks[i] += blocks[k]
            blocks.pop(k)
            return nxt

        def delete(x):
            i = at(x)
            blocks[i] = tuple(y for y in blocks[i] if y != x)
            if not blocks[i]:
                blocks.pop(i)

        def insert_after(x,y):
            i = at(x)
            j = blocks[i].index(x)+1
            blocks[i] = blocks[i][:j]+(y,)+blocks[i][j:]

        a = right(0)
        b = right(1 if a%2 else 2)
        delete(3)
        insert_after(4,n)
        c = right(n)
        delete(c if c%2 else n)
        k = blocks.index(min(blocks))
        outcome = tuple(blocks[k:] + blocks[:k])
        outcomes[(a,b,c)][outcome] += 1
    for row in outcomes.values():
        reference = next(iter(row))
        assert all(sorted(order) == sorted(reference) for order in row)
        assert len(row) == factorial(len(reference)-1)
        assert len(set(row.values())) == 1
    return len(outcomes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = ordinary = 0
    for n in range(3,7):
        a,b = exhaustive(n)
        count += a
        ordinary += b
    print(f"{count} exhaustive transitions, {ordinary} ordinary", flush=True)
    total,worst = random_runs()
    print(f"{total} random transitions, max old profiles affected {worst}", flush=True)
    histories = check_block_exposure(9)
    print(f"Uniform residual block order for {histories} exposure histories")
