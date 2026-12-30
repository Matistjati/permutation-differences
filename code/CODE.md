# Finding two permutations with prescribed modular sums

Build with a C++17 compiler. The elementary solver is self-contained.
The fast deterministic solver and its tests use GMP with C++ support and a compiler with
128-bit integers, such as GCC on x86-64. The test scripts use Python 3.

```sh
g++ -std=c++17 -O3 modulargame.cpp -o modulargame
g++ -std=c++17 -O3 frequent.cpp -o frequent
g++ -std=c++17 -O3 fast.cpp -lgmpxx -lgmp -o fast
```

Alternatively run `make -j2` for all three executables in `build/`.

## Input and output

The first integer is the number of cases. Each case consists of a positive length
$n$ followed by $n$ signed 64-bit integers. Whitespace separates tokens. Inputs are
reduced modulo $n$. For a feasible case the default output consists of `YES` and
two permutations $a,b$ of $0,\ldots,n-1$ with $a_i+b_i\equiv x_i\pmod n$.
For any other case the program prints `NO`. A case is feasible exactly when
the sum of its entries is zero modulo $n$. Occurrences retain their input order.

Example input

```text
2
5 1 4 2 3 0
3 0 0 1
```

Output from the elementary deterministic solver

```text
YES
4 1 3 2 0
2 3 4 1 0
NO
```

With `--chairs`, each successful case gives `YES` and one row in the
[Chair Game](https://po.kattis.com/problems/chairgame) convention. Supply the original
displacements in $1,\ldots,n$. The output gives the displacement at each starting
chair, writing $n$ for residue zero. Internally occurrence $i$ goes from position
$p_i=-b_i$ to position $q_i=a_i$. The example above gives the row `5 2 4 1 3`.

## Algorithms

| Executable and option | Construction in the paper |
| --- | --- |
| `modulargame` | Deterministic batches, $O(n^{3/2})$ time and $O(n)$ words |
| `modulargame --random` | Uniform ordered pairs in input order, $O(n^{3/2})$ expected time |
| `modulargame --short` | Uniform order of occurrences, testing both orientations, expected $O(\min(n^{3/2},n^{4/3} f^{1/3}))$ for maximum multiplicity $f$ |
| `frequent` | Randomised exchanges for lists with frequent values, $\widetilde O(nJ)$ expected time |
| `fast` | Deterministic batches, energy reduction and exact rounding, $\widetilde O(n^{4/3})$ time and $\widetilde O(n)$ words |
| `fast --quick` | Skips the hole changes when the current energies already meet the sufficient bounds |

All programs accept `--chairs`. Use either `--random` or `--short` with `modulargame`.
They use the standard library's `mt19937_64` seeded from `random_device`.
Timing theorems use independent uniform choices. Every possible sequence of
valid choices preserves correctness. The option `fast --stats` writes counts to
standard error. Exact convolutions in this implementation use packed integers
and GMP. The near-linear arithmetic bounds in the paper refer to the stated
word model. The implementation uses bounded indices and assumes available memory.
For `fast` and `frequent`, $1\le n\le\lfloor\mathrm{INT\_MAX}/4\rfloor$.

To compute $J$, sort the counts $f_1,\ldots,f_S$ in decreasing order and take the
least $j$ with $j(f_1+\cdots+f_j)\ge n$. The `frequent` solver starts with one
value everywhere, reduces count allowances in phases, then finishes with the
shorter reflection. Use `--stats` for $J$ and the counts of each kind of update.

These programs target cyclic groups. The stronger Las Vegas bound in the paper
uses a different algorithm with additional exchanges and flow computations.

## Tests

Run `make -j2 all tests` followed by `make check`. Keep assertions enabled.
To run only a small selection of tests, execute

```sh
build/verify_fast --smoke
python3 -B tests/check_cli.py build
```

The full run checks exhaustive ordered inputs through length 7 against brute force,
multisets of lengths 8 through 12 against the criterion, large and structured cases,
exact convolution, merging, both output formats and the constructions used for
the restricted lower bounds. `tests/check_reflections.py` tests the two-reflection
update on exhaustive small cases and random batches. It checks feasibility, the
changed label multiset and the minimum gain. The largest lower-bound tests can use
hundreds of MB.
