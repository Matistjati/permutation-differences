# From the charge bound to the returned permutations

> The full Lean library described here is in `anc/lean/` of the paper's Hexagon
> submission, not in this repository. Paths ending in `.lean` refer to that
> directory. Copy `COVERAGE.md` there before running `Audit.lean`.

For the uniform result start at fifth_law (`ModularGame/Outputs/Main.lean`).
For the algorithm that makes its choice from the input multiplicities use
`adaptive_law` in the same file. The two cyclic statements are
`fifth_cyclic_law` and `adaptive_cyclic_law`. All declaration names are
relative to `ModularGame`.

The input to each main theorem is a zero-sum list indexed by a finite
set of the same size as the group. Negating the second permutation
converts the ordered sums to differences. Write $n$ for the group
order, $w=\max(1024,1+\lfloor\log_2 n\rfloor)$, $S$ for the
number of distinct labels and $J$ for the first $j$ for which the
$j$ most frequent labels have at least $n/j$ occurrences in total.

| Theorem | Upper bound on limiting mean charge |
| --- | --- |
| `fifth_law` | $2 n^{6/5} w^{5201}$ |
| `adaptive_law` | $2 n \min(n^{1/5},J,n/S) w^{5201}$ |

## How to read the conclusion

The definition `Outputs.Successful` supplies a report, the distribution
of returned pairs for each cutoff, and the corresponding mean charge.
Its first conjunct is a derivation for the specified algorithm.
The distribution and charge are indices of that derivation. For
example, the branch for recursive calls specifies both the operation on
the tuple of returns and its expected charge.

For a real-valued test $u$ on pairs, $E_t(u)$ is the expectation at
cutoff $t$ with value zero on timeout. A test need not be an indicator.
In particular $E_t(1)$ is the chance of returning a pair, and
$E_t(1_{\{z\}})$ is the chance of returning $z$. The proof gives the
following guarantees.

1. At every cutoff the law has mass at most one. Every pair of
   positive mass has a legal execution and satisfies all the input
   equations. Some such pair occurs with positive mass at a finite cutoff.
2. The probability of finishing tends to one. The laws converge on
   every test, and the limiting law has mass one and the same support
   restriction. The conclusion makes no uniformity claim about the
   distribution on witnesses.
3. At every cutoff the mean charge is at most the report's cost
   bound. Both quantities converge and the limiting mean is at most
   the bound in the table. These are expectations over the random
   choices, including failed attempts. Individual runs can cost more.

The scalar Reserve.Layer (`ModularGame/Reserve/Program.lean`) pairs
a numerical report with a legal witness path. The path alone need not
have positive probability under the particular choices of a process.
The stronger Outputs.Node (`ModularGame/Outputs/Node.lean`) recurrences
compute the law itself. Node.check (`ModularGame/Outputs/Linked.lean`)
certifies its support. Refines (`ModularGame/Outputs/Generate.lean`)
shows that every admitted scalar process on a zero-sum instance has
a distribution-valued refinement with the same charge and probability
bounds. This need not retain the particular path in the scalar proof.
The final witness in `Outputs.Successful` is extracted from the law.

## Where the distribution comes from

* Frequent (`ModularGame/Outputs/Frequent.lean`) and
  Dense (`ModularGame/Outputs/Dense.lean`) propagate tests along
  the corresponding process trees. Failed attempts end a branch at
  the cutoff. Partial (`ModularGame/Outputs/Partial.lean`) proves
  the analogous statement for a partial matching.
  Fourth (`ModularGame/Outputs/Fourth.lean`) and
  Last (`ModularGame/Outputs/Last.lean`) choose a legal completion
  separately for every possible terminal matching.
* Walk (`ModularGame/Outputs/Walk.lean`) starts the trial process at
  the partial matching actually reached. Its terminal state determines
  which correction (`ModularGame/Outputs/Correction.lean`) law to use.
  Pool (`ModularGame/Outputs/Pool.lean`) averages over the first sample
  and includes the outer restart. Positive mass at a finite cutoff
  implies positive limiting chance for the corresponding sample before
  that restart.
* Calls (`ModularGame/Outputs/Calls.lean`) forms the product law for
  independent subcalls. The expectation of a continuation is zero
  unless every subcall returned a pair. ReturnLaw (`ModularGame/Outputs/ReturnLaw.lean`)
  evaluates the chosen continuation on each such tuple. The mean charge
  is the sum of child means plus the expectation of the continuation
  charge. The proof applies `Reserve.Family.Post.dominates` to this
  product law. The bound is uniform over all correct tuples and the
  dominance lemma itself also works for dependent tuples satisfying
  the stated probability bound.
* Converge (`ModularGame/Outputs/Converge.lean`) and
  Records (`ModularGame/Outputs/Records.lean`) prove the limit and
  comparison statements. The finite distribution may change as the
  cutoff increases. In particular, if an inner attempt times out, a
  restart might yield a different output. In this case the proof uses
  the limit of the geometric sum with varying parameters.

## Every admitted choice

Universal (`ModularGame/Outputs/Universal.lean`) quantifies over the
distributional constructions themselves. `Outputs.every_fifth` and
`Outputs.every_adaptive` prove correctness and the limiting bounds
for every report, law and fee sequence generated by the rules.
First the proof recovers convergence from the constructors. It can
then extract a witness of positive probability and apply the scalar
inequality to the same report. In Price (`ModularGame/Outputs/Price.lean`)
the corresponding envelope statements give, for every outer cutoff,

$$
0\le r.\mathrm{done}(t)\le E_t(1)\le1,\qquad
0\le \mathrm{paid}(t)\le r.\mathrm{cost}(t).
$$

These inequalities refer to the law that uses the exact conditional
trade samplers and their full mean prices. Their prices include
rejected draws.

## One cutoff including exchange requests

Cutoff.Main (`ModularGame/Cutoff/Main.lean`) gives a second, more
literal computation. Start with `Cutoff.fifth` or `Cutoff.adaptive`.
For every process above, these theorems construct a process with
the **same limiting law on pairs and the same limiting expected charge**.
The number $t$ caps each retry loop, including each acquisition of
a trade. It is a limit per loop. Total work in an execution can
exceed $t$.

1. In early placement (`ModularGame/Operational/Partial/Synchronized.lean`)
   and dense support, a failed draw consumes its fee. Timing out during
   acquisition ends this stage without an output. A completed but rejected
   walk can lead to another walk. Distinguishing these outcomes matters
   when a stage already has a positive chance of rejection.
2. The correction block (`ModularGame/TemplateCut/Main.lean`) caps
   every request and the restart of the whole block. For nonnegative
   tests its mass is bounded by the conditional version at the same
   cutoff. Its price obeys the corresponding inequality.
3. Walk (`ModularGame/Cutoff/Walk.lean`) composes acquisition, the
   bounded walk controller and correction. The outer restart (`ModularGame/Cutoff/Dense.lean`)
   treats an interrupted attempt as unsuccessful. At this level
   a later success can take the place of an earlier timeout.
4. Return (`ModularGame/Cutoff/Return.lean`) uses independent child
   laws and charges every child, including when another child times
   out. On success it uses the appropriate capped postprocessing for
   that particular tuple. Node (`ModularGame/Cutoff/Node.lean`) applies
   the same construction at every level.

The key comparison in Core (`ModularGame/Cutoff/Core.lean`) is
`Cutoff.Same`. It applies to every real-valued test and to the charge.
It commutes with composition because the successful branches are
finite sums, or use one fixed terminal law with continuity on the
states that it can reach. It commutes with restart by the geometric
sum formula with varying parameters.

Support (`ModularGame/Cutoff/Support.lean`) also recovers the legal
trace for a finite-cutoff answer. The larger cutoff can give a
different answer by completing an earlier attempt. Thus the proof
uses a weaker inequality. Fix $t$. There is a finite $D_t>0$ such
that for each $s\ge t$ and nonnegative test $u$, the capped
expectations satisfy $E_t(u)\le D_t E_s(u)$. For a restart of a
growing law one can take $D_t=t+1$ by keeping just the first
attempt at $s$. For independent child calls the factors multiply.
Consequently the support of the limiting law is **exactly the union
of the finite capped supports**. A pair of positive mass at any
finite cutoff also has positive mass for the corresponding
conditional process at some cutoff, by `Cutoff.Shared.finite`.
No uniform lower bound on witness probabilities is claimed.

## From the input to the chairs

InputScan (`ModularGame/Adaptive/Scan.lean`) counts labels, links
values into frequency buckets and traverses the positive buckets in
decreasing order. It finds $J$ and $S$ in at most $64n$ charged
operations, including initialisation. Select (`ModularGame/Cutoff/Select.lean`)
uses these two integers for the actual branch comparisons.

For a zero-sum instance, `Cutoff.ordered` supplies the selected
process. `Cutoff.chairgame` specialises it to cyclic groups.
`Cutoff.printed` charges the initial scan on all branches and
reserves one further output record per occurrence. Including
both additions gives the bound

$$
3n\min(n^{1/5},J,n/S)w^{5201}.
$$

For a pair $(a,b)$ of returned permutations, the
chair conversion (`ModularGame/Applications/Chairs.lean`) puts
$x_i$ at chair $-b_i$ and sends its occupant to $a_i$. The function
on chairs preserves the input multiplicities by `Chairs.multiplicity`.
Success and the output test laws are pushed forward by this same map
at every cutoff.

## Scope of the cost model

Some charges are uniform allowances for a family of operations.
In particular the early marking pass (`ModularGame/Operational/Marked.lean`)
has the same result as the greedy rule and uses at most
$10mQ(j+1)$ marking accesses per scan. Adding them to the walk
charge costs at most a factor eleven. The separate
pairwise comparison budget (`ModularGame/Operational/JointScan.lean`)
applies in the long phase. The weighted depth estimate (`ModularGame/Reserve/WeightedDepth.lean`)
also bounds the sum of local budgets after multiplying the budget
at depth $i$ by $i+1$.

The proof works with group operations, finite tables, scan lengths,
path charges and the other costs specified in the library. It does
not verify an executable implementation, a source of independent random
bits, the machine costs of every deterministic
choice, or the memory bound. For those claims see the manuscript.
The [full guide](README.md) and [statement index](COVERAGE.md)
describe the alternative constructions and the scope of each result.
