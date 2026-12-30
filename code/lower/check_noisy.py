"""Finite tests of the bounds in short-noisy.tex. Use python3 -B."""
from itertools import permutations
from random import Random

from check_short_pairs import apply, arc_list, arrays
from check_adaptive import assignments, view


def inspect(state, owner, context, s, t, x):
    named, _, marks, touches, positions = context
    path = arc_list(owner, s, t, x)
    j = sum(state[p] >= 2 for p in path)
    assert x >= 2 or s in touches or t in touches or j == 0
    new = apply(state, s, t, x, path)
    updated, _, new_marks, _, _ = view(new)
    deleted = named.keys() - updated.keys()
    inserted = updated.keys() - named.keys()
    assert len(deleted) <= j+1 and len(inserted) <= j+1
    assert len({positions[p] for p in path}) <= 4*(1+j)+j
    changed = {p for p in named if named[p] != updated.get(p)}
    assert len(changed) <= 8*j+12
    altered = {p for p in marks if marks[p] != new_marks.get(p)}
    added = {p for p in new_marks if new_marks[p] != marks.get(p)}
    assert len(altered) <= 10*j+12 and len(added) <= 10*j+13
    return new, j


def exhaustive():
    count = aggregate = maximum = 0
    for n in range(3, 7):
        for state in assignments(n, n):
            owner, holes = arrays(state)
            context = view(state)
            for x in range(n):
                visits = [0]*n
                for s,t in permutations(holes,2):
                    _, j = inspect(state, owner, context, s, t, x)
                    visits[(s+t+x)%n] += j
                    maximum = max(maximum, j)
                    count += 1
                assert max(visits) <= len(context[2])
                aggregate += n
    print(f"{count} exhaustive updates, {aggregate} budgets, maximum visits {maximum}")


def random_runs():
    rng = Random(670386)
    count = maximum = 0
    for n in (71,185,512):
        for r in (1,n//10,n//3,n-1):
            for _ in range(3):
                state = (-1,)*n
                labels = ([rng.randrange(2) for _ in range(n-r)] +
                          [rng.randrange(2,n) for _ in range(r)])
                rng.shuffle(labels)
                for x in labels[:-1]:
                    owner,holes = arrays(state)
                    s,t = rng.sample(holes,2)
                    state, j = inspect(state,owner,view(state),s,t,x)
                    count += 1
                    maximum = max(maximum,j)
    print(f"{count} seeded updates, maximum visits {maximum}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    exhaustive()
    random_runs()
