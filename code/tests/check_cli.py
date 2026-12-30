"""Independent format and witness checks for all cyclic front ends."""
from itertools import product
from pathlib import Path
import random
import subprocess
import sys


def cases():
    for n in range(1, 6):
        yield from product(range(n), repeat=n)
    rng = random.Random(20261229)
    for n in [2, 7, 8, 11, 12, 27, 63, 64, 81, 127, 128, 511, 1000, 2048]:
        for pool in [list(range(n)), [0, 1], [1, n], [-2**63, 2**63-1, 0, -n]]:
            x = [rng.choice(pool) for _ in range(n)]
            x[-1] = -sum(x[:-1]) % n
            yield tuple(x)
            x[-1] += 1
            yield tuple(x)


def verify(binary, options, inputs):
    data = [str(len(inputs))]
    for x in inputs:
        data.extend([str(len(x)), " ".join(map(str, x))])
    out = subprocess.run([binary, *options], input="\n".join(data) + "\n",
                         text=True, capture_output=True, check=True).stdout.splitlines()
    current = iter(out)
    for x in inputs:
        n = len(x)
        if sum(x) % n:
            assert next(current) == "NO"
            continue
        assert next(current) == "YES"
        row = list(map(int, next(current).split()))
        if "--chairs" in options:
            expected = sorted(i % n or n for i in x)
            assert sorted(row) == expected
            assert len({(i + d) % n for i, d in enumerate(row)}) == n
        else:
            row2 = list(map(int, next(current).split()))
            assert sorted(row) == sorted(row2) == list(range(n))
            assert all((a + b - v) % n == 0 for a, b, v in zip(row, row2, x))
    assert next(current, None) is None


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    directory = Path(sys.argv[1] if len(sys.argv) > 1 else "build").resolve()
    inputs = list(cases())
    runs = 0
    for name, flags in [("modulargame", ["--random", "--short"]), ("fast", ["--quick"]), ("frequent", [])]:
        for opts in [[], ["--chairs"]] + [[flag] + side for flag in flags for side in [[], ["--chairs"]]]:
            verify(directory / name, opts, inputs)
            runs += 1
    print(f"{runs} modes × {len(inputs)} cases passed CLI and output checks")

