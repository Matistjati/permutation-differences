"""Exact small cases for fresh-source eviction on alternating binary prefixes.

Run with python3 -B lower/check_eviction.py. Only the standard library is needed.
No random choices or truncations are used. A state records the displacement
type assigned at each source, or -1 at an unassigned source. Type 0 is
displacement zero. Type 1 is displacement step, of order n/step.
"""

from collections import defaultdict
from fractions import Fraction


def owners(state, step):
    n = len(state)
    inverse = {(h + step * x) % n: h for h, x in enumerate(state) if x >= 0}
    assert len(inverse) == n - state.count(-1)
    return inverse


def attempts(state, pending, step):
    """Return all outcomes of one draw. A collision leaves a pending label."""
    inverse = owners(state, step)
    for h, label in enumerate(state):
        if label != -1:
            continue
        destination = (h + step * pending) % len(state)
        next_state = list(state)
        next_state[h] = pending
        if destination not in inverse:
            yield tuple(next_state), False
        else:
            p = inverse[destination]
            assert state[p] == 1 - pending
            next_state[p] = -1
            yield tuple(next_state), True


def solve(matrix):
    """Gaussian elimination of a nonsingular augmented rational matrix."""
    length = len(matrix)
    for i in range(length):
        pivot = next(j for j in range(i, length) if matrix[j][i])
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        row = matrix[i]
        for j in range(i + 1, length):
            target = matrix[j]
            if target[i]:
                factor = target[i] / row[i]
                for k in range(i, length + 1):
                    target[k] -= factor * row[k]
    answer = [Fraction()] * length
    for i in range(length - 1, -1, -1):
        row = matrix[i]
        tail = sum(row[j] * answer[j] for j in range(i + 1, length))
        answer[i] = (row[-1] - tail) / row[i]
    return answer


def two_hole_mean(state, pending, step):
    """Compute (a+1)(b+1) independently from the two backwards paths."""
    inverse = owners(state, step)
    holes = [i for i, x in enumerate(state) if x == -1]
    assert len(holes) == 2
    parameter = step * pending + sum(holes)
    product = 1
    for s in holes:
        vertices = 1
        while (q := (parameter - s) % len(state)) in inverse:
            s = inverse[q]
            vertices += 1
            assert vertices <= len(state)
        product *= vertices
    return product


def block(initial, occupied, ones, out, step):
    """Sum the transient visits within a block of fixed occupied destinations.

    The attempted insertion has a fixed total count of units, pending one
    included. That count and the current state determine the pending bit.
    """
    states = list(initial)
    n = len(states[0])
    m = n - len(occupied)
    pos = {state: i for i, state in enumerate(states)}
    transitions = []
    for state in states:
        assert frozenset(owners(state, step)) == occupied
        pending = ones - state.count(1)
        assert pending in (0, 1)
        options = list(attempts(state, pending, step))
        assert len(options) == m
        transitions.append(options)
        for new, collision in options:
            if collision and new not in pos:
                pos[new] = len(states)
                states.append(new)
    length = len(states)
    # A_ij counts choices leading from i to j on a collision. If f is the
    # initial probability vector, the visit counts solve (m I - A^T) z = m f.
    matrix = [[Fraction()] * (length + 1) for _ in states]
    for i, state in enumerate(states):
        matrix[i][i] += m
        matrix[i][-1] += m * initial.get(state, Fraction())
        for new, collision in transitions[i]:
            if collision:
                matrix[pos[new]][i] -= 1
    assert all(matrix[i][j] == matrix[j][i]
               for i in range(length) for j in range(i))
    visits = solve(matrix)
    assert all(x > 0 for x in visits)
    for i, options in enumerate(transitions):
        for new, collision in options:
            if not collision:
                assert new.count(1) == ones and new.count(-1) == m - 1
                out[new] += visits[i] / m
    if m == 2:
        check = sum(prob * two_hole_mean(state, ones - state.count(1), step)
                    for state, prob in initial.items())
        assert check == sum(visits)
    return sum(visits), len(states)


def total_cost(n, step=1):
    assert n % step == 0 and step < n
    law = {(-1,) * n: Fraction(1)}
    total = Fraction()
    state_count = 0
    for i in range(n - 1):
        by_occupied = defaultdict(dict)
        for state, probability in law.items():
            assert state.count(-1) == n - i and state.count(1) == i // 2
            by_occupied[frozenset(owners(state, step))][state] = probability
        law = defaultdict(Fraction)
        episode = Fraction()
        for occupied, initial in by_occupied.items():
            cost, size = block(initial, occupied, (i + 1) // 2, law, step)
            episode += cost
            state_count += size
        assert sum(law.values()) == 1
        total += episode
    r = n // step
    for state in law:
        h = state.index(-1)
        partial = state[h % step::step]
        assert partial.count(1) == ((n - 1) // 2) % r
        for i in range(step):
            if i != h % step:
                assert len(set(state[i::step])) == 1
    return total, episode, state_count


if __name__ == "__main__":
    print("    n    r    total mean    two-hole mean    total/(nr)    transient states")
    for size in range(3, 11):
        for order in range(2, size + 1):
            if size % order:
                continue
            total, last, count = total_cost(size, size // order)
            print(f"{size:5d} {order:4d} {float(total):13.7f} {float(last):16.7f}"
                  f" {float(total)/(size * order):13.7f} {count:19d}", flush=True)
