"""Finite tests for short-advice.tex. Run with python3 -B lower/check_advice.py."""
from itertools import product
from random import Random

from check_short_pairs import apply, arc_list, arrays
from check_ordered_binary import literal_gaps, merge, partial_update


def literal(records):
    # Records in clockwise order, starting at the buffer.
    return tuple(x for _,a,b in records for x in ([1]*a + [-1] + [0]*b))


def check_step(records, kinds, s, t, x):
    # Keep the abstract name of the receiver when two intervals merge.
    order = list(records)
    source = {}
    i = 0
    for name in order:
        _,a,b = records[name]
        source[name] = i+a
        i += a+b+1
    state = literal(records.values())
    owner,_ = arrays(state)
    path = arc_list(owner, source[s], source[t], x)
    result = apply(state, source[s], source[t], x, path)
    changed,length,lost,bit = partial_update(records,s,t,x)
    assert length == len(path)
    receiver = order[(order.index(lost)+2*bit-1) % len(order)]
    nxt = merge(changed,lost,bit,receiver)
    assert kinds[lost] == x
    # Compare modulo rotation by tracking the actual surviving hole.
    anchor = next(iter(nxt))
    start_hole = (source[anchor]+changed[anchor][1]-records[anchor][1]) % len(state)
    offset = (start_hole - nxt[anchor][1]) % len(state)
    assert literal(nxt.values()) == result[offset:]+result[:offset]
    return nxt,length,lost


def masses(records,kinds):
    return [sum(r[1+x] for key,r in records.items() if kinds[key] == x)
            for x in (0,1)]


def cross(records,i,j):
    if records[i][1] <= records[j][2]:
        return j,i,0
    return i,j,1


def exhaustive():
    count = 0
    # Test every possible pattern of small records for each cross pair.
    for h in (1,2,3):
        kinds = [None] + [0]*h + [1]*(4-h)
        for profile in product(range(3),repeat=8):
            rec = [(0,1,1)] + [(0,*profile[2*j:2*j+2]) for j in range(4)]
            records = dict(enumerate(rec))
            a,b = masses(records,kinds)
            for i,j in product(range(1,h+1),range(h+1,5)):
                s,t,x = cross(records,i,j)
                after,length,_ = check_step(records,kinds,s,t,x)
                aa,bb = masses(after,kinds)
                assert a-aa == b-bb == length//2 and length%2 == 0
                assert all(after[k][1+kinds[k]] <= records[k][1+kinds[k]]
                           for k in after if k)
                count += 1
    return count


def random_profile(n,m,rng):
    # Start with exactly a balanced reserve as in the theorem.
    unit = (n-1)//2-(m-1-m//2)
    order = [1]*unit+[0]*(n-m-unit)
    rng.shuffle(order)
    state = (-1,)*n
    for x in order:
        owner,holes = arrays(state)
        s,t = rng.sample(holes,2)
        state = apply(state,s,t,x,arc_list(owner,s,t,x))
    data = list(literal_gaps(state,1).values())
    j = rng.randrange(m)
    return data[j:]+data[:j]


def continuation(data,h0,rng):
    m = len(data)
    kinds = [None] + [0]*h0 + [1]*(m-1-h0)
    records = dict(enumerate(data))
    n = len(literal(data))
    P = sum((a+b+1)**2 for _,a,b in data)
    A,B = masses(records,kinds)
    delta = abs(A-B)
    cross_cost = external = internal = 0
    while True:
        classes = [[key for key in records if kinds[key] == x] for x in (0,1)]
        major = sorted(classes,key=len,reverse=True)
        p,q = map(len,major)
        if p < 32:
            break
        a,b = masses(records,kinds)
        if 64*q >= p:
            s,t,x = cross(records,rng.choice(classes[0]),rng.choice(classes[1]))
            updated,length,_ = check_step(records,kinds,s,t,x)
            aa,bb = masses(updated,kinds)
            assert a-aa == b-bb == length//2
            assert length%2 == 0
            cross_cost += length
            external += 1
        else:
            group = major[0]
            x = kinds[group[0]]
            M = (a,b)[x]
            assert M <= 2*((p*P)**0.5+delta)
            eligible = [group[j] for j in range(1,p-1)
                        if all(records[i][1+x]*p <= 8*M
                               for i in group[j-1:j+2])]
            assert 2*len(eligible) >= p
            s,t = rng.sample(eligible,2)
            updated,length,_ = check_step(records,kinds,s,t,x)
            aa,bb = masses(updated,kinds)
            assert (a,b)==(aa,bb) and length*p <= 16*M
            assert all(updated[key][1+x]*p <= 24*M
                       for key in updated if updated[key] != records[key])
            internal += 1
        assert abs(aa-bb)==delta
        records = updated
    assert cross_cost <= n
    return external, internal


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = exhaustive()
    print(f"{count} exhaustive cross-class transitions",flush=True)
    rng = Random(299121)
    counts = []
    for _ in range(10):
        for m in (120,197,245):
            data = random_profile(2*m+17,m,rng)
            counts.append(continuation(data,m//2,rng))
            # The deterministic continuation bound allows arbitrary profiles.
            synthetic = [(0,rng.randrange(9),rng.randrange(7)) for _ in range(m)]
            for h0 in (0,1,m//2,m-2,m-1):
                counts.append(continuation(synthetic,h0,rng))
    external,internal = map(sum,zip(*counts))
    print(f"{len(counts)} continuations, {external} cross-class and "
          f"{internal} internal steps")
