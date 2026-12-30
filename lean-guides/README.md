# Lean proofs for modular permutation sums

> The full Lean library described here is in `anc/lean/` of the paper's Hexagon
> submission, not in this repository. Paths ending in `.lean` refer to that
> directory. Copy `COVERAGE.md` there before running `Audit.lean`.

The library proves the zero-sum criterion, a quantitative ordered
witness count, deterministic constructions, randomized constructions,
and lower bounds for restricted operations. Cost statements concern
explicit mathematical charges. The library treats the extended
randomized proof separately from the earlier fourth-root construction.
The project also contains proofs for earlier versions of the paper.

## Reproducing the checks

Install Lean via elan, with Git and a network connection for the first
download. From this directory run

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean Audit.lean
```

The cache command fetches precompiled mathlib dependencies and can be
omitted if the required dependencies are already built. The project pins
Lean `v4.35.0-rc3` in `lean-toolchain` and mathlib revision
`c55e6e786f49471c72fbddbec5415808896aec1e` in `lake-manifest.json`.
Keep the manifest when copying the project. Local downloads and build
products under `.lake/` are disposable.

The root target `ModularGame.lean` imports the proofs. `Axioms.lean`
prints the transitive axiom dependencies of the main results. They are
limited to `propext`, `Classical.choice`, and `Quot.sound`.
`Audit.lean` enforces the same restriction
for every declaration in the import closure under `ModularGame`,
including private declarations. It also checks that the declaration
names in `COVERAGE.md` resolve in that closure.

## Main statements

All names below live in the namespace `ModularGame`. An input is a map
`x : I → G` with `I` a finite set of occurrence indices and `G` a finite
abelian group of the same size `n`. Distinct indices may have equal values.
The two output permutations are equivalences from `I` onto `G`.

| Statement | What is proved |
| --- | --- |
| `Cutoff.ordered`, `Cutoff.chairgame` | The adaptive process with one cutoff for all retry loops produces correct sums and chair assignments. With the histogram and output allowance the limiting mean is at most `3 n min(n^(1/5), J, n/S) w^5201`. |
| `fifth_law`, `fifth_cyclic_law` | The fifth-root process has finite-cutoff output laws converging to total mass one, supported on correct witnesses. The limiting expected charge is at most `2 n^(6/5) w^5201`. |
| `adaptive_law`, `adaptive_cyclic_law` | The same distributional conclusion holds with the adaptive bound `2 n min(n^(1/5), J, n/S) w^5201`. |
| `fifth_abelian`, `fifth_cyclic` | Every zero-sum input admits an ordered witness and a recursive randomized process with limiting success one and expected charge bounded by `2 n^(6/5) w^5201`. |
| `adaptive_abelian`, `adaptive_cyclic` | Choosing by the input counts improves the bound to `2 n min(n^(1/5), J, n/S) w^5201`. Here `w = max(1024,⌊log₂ n⌋+1)`. |
| `hall`, `modular_criterion` | Ordered sums of two permutations are exactly the zero-sum inputs. The cyclic version takes `x : Fin n → ZMod n` with `n ≠ 0`. |
| `witness_count` | Every zero-sum input of size `n ≥ 2` has at least `n! (n−1)! / (n−1)^(n−1)` ordered witnesses. The theorem uses natural cardinalities and clears the denominator. |
| `Matching.extend_valid`, `Matching.path_extend_eq` | Every two-hole insertion preserves validity and the paths ending at unselected holes of the same reflection. |
| `Matching.trace_exists`, `Matching.Trace.length_eq`, `Matching.Trace.holes_eq` | Backward search terminates, its successful lookups count the arcs of the reflected path exactly, and its returned vertex implements the hole-array update. |
| `Matching.batch_exec` | Any ordering of a disjoint batch works with its initial sum of path lengths, bounded by the current number of assigned indices. |
| `Matching.Plan.expected_two`, `Matching.Average.tail`, `random_tail` | For uniform ordered pairs the expected number of successful lookups is at most `2 n √n`. The probability of exceeding `5 n √n` is at most `exp(−√n)`. The finite decision trees allow adaptive choices of the next unused occurrence. |
| `deterministic_bound`, `elementary_abelian` | A zero-sum input admits a schedule producing an ordered witness with total charge at most `960004 n √n`. The bound also holds for every admissible schedule by `Schedule.initial`. |
| `fast_cyclic`, `fast_abelian` | A zero-sum input admits a construction trace and ordered witness with total charge at most `fastBudget n L = 30000000000 n L (⌊log₂ n⌋+1)²`, where `L³ ≤ n < (L+1)³`. Both versions discharge all mathematical subroutine hypotheses within the library. |
| `quarter_abelian`, `quarter_cyclic` | With `L = ⌈n^(1/4)⌉`, `w ≥ 16`, and `n < 2^w`, every zero-sum input admits ordered witnesses and a trace with at most `2^115 L w¹¹` successful batches and `2^122 n L w¹³` counted work. These are existence bounds on the selected traces. |
| `Hierarchy.frequent_abelian`, `Hierarchy.frequent_half` | If at most `L` values carry at least `n/L` occurrences and `n < 2^h`, the complete finite retry process converges to success probability one, with limiting expected charge at most `1024 n L (h+2)^6`. |
| `expected_abelian`, `expected_cyclic` | Every zero-sum input admits a process with limiting success one and expected charge at most `2^75 n L w^6` if `n ≤ L⁴`, `w ≥ 16` and `n < 2^w`. |
| `Operational.short_probability`, `Operational.flow_probability`, `Operational.lists_probability` | Under the numerical and reserve assumptions of their respective branches, every good first pool gives at least `1/64` chance of an accepted batch. |
| `Reserve.Flight.check` | The capped trials and subsequent correction admit a joint charge and success bound, including the actual terminal law. |
| `Adaptive.adaptive` | Given a fifth-root branch, integer comparisons choose the minimum of its scale, `J` and `n/S`, within a factor two for rounding. |
| `Lower.best_scale`, `Lower.worst_exact` | Bounds for the best allowed insertion in a prescribed partial state. |

## Fifth-root construction and the adaptive theorem

The four existence theorems are in `ModularGame.Reserve.Main`.
They assume equality of the input and group cardinalities and
a zero-sum input. The cyclic versions use `Fin n` and `ZMod n`
with `n ≠ 0`. All scale hypotheses are discharged. The statements
are finite inequalities for the charge model.

`Adaptive.Result` returns the two permutations, a limiting charge
`c`, and two sequences indexed by a common finite retry cutoff.
The first sequence converges to `c` and the second to one.
The result also returns the exact additive equations and the
selected trace predicate. In the fifth-root branch this predicate
is `Reserve.Fifth`. It specifies a tree of `Reserve.Layer` proofs
with checked recursive calls and actual output permutations.
`Reserve.Layer.sum` checks the equations for every admitted tree.

The companion theorems `fifth_all` and `adaptive_all` in
`ModularGame.Reserve.Every` give the same bounds for **every
certified process** in the respective relation. The bounds apply
to the limiting expected charges of these processes. Individual
random executions can exceed them. The returned permutations
can come from a separate legal route on the same input. The
soundness proof supplies a correct witness and convergence of
the process reports, without specifying the full probability law
of the output permutations.

### How to follow the proof

1. Set `T = ⌈n^(1/5)⌉`, `w = Reserve.scaleLog n` and `Λ = w^200`.
   The same `w` and `Λ` apply below the root, while `T` uses
   the local group order. When `T < Λ^100` the fourth-root
   algorithm works with parameter `T Λ^25` since its fourth power
   is at least `n`. This handles the entire small range.
2. In the remaining range take `L = T Λ^10` and `M = ⌈n/L²⌉`.
   `Reserve.Base.split` and `Reserve.Base.middle` distinguish
   the frequent-value case from the light mass needed for
   `Reserve.moderate`. The latter uses direct completion, the
   sampled reserves and walk trials, or proper subgroups.
   The sections on long walks and terminal correction below
   describe the component laws.
3. `Reserve.Size.prep` bounds the explicit initial allowance for
   preliminary scans, list table work and the generator searches
   by `3 n L Λ³`. `Reserve.Base.attempt_bound` includes this
   amount on every restart. Success of a single attempt is at
   least `1/4`. The per-node bound, excluding the recursive calls,
   is `Reserve.nodeCap n T Λ = n T Λ^26`.
4. A subgroup node fixes one padded list per quotient class.
   The child orders sum to `n`, and each is at most `n/2`.
   `Reserve.Family.respond` supplies postprocessing that works
   for every tuple of correct child permutations. The
   `Reserve.Layer.subgroup` constructor records all the child
   runs, their answers and the parent output.
5. `Reserve.by_depth` uses the depth condition `n < 2^j`.
   `Reserve.at_root` yields the total bound `n T w Λ^26`.
   The inequalities `T ≤ 2 n^(1/5)` and `w Λ^26 = w^5201`
   give `fifth_abelian`. The input-sensitive selection in
   `adaptive_abelian` uses the proved estimates for `J` and the
   dense-support algorithm.

### Interpreting the reported charge and probability

At a subgroup node the reported cost is an upper bound on
the expected charge. The reported success is a lower bound
on the probability of completion. `Reserve.familyReport` adds
all child charges and a uniform bound for the return operations.
For child success bounds `sᵢ(t)` at cutoff `t`, its success
bound is

    max(0, 1 − ∑ᵢ (1 − sᵢ(t)) − (1/2)^t).

`Reserve.failed_calls` proves the union bound for any joint law
satisfying the individual lower bounds. `Reserve.Family.Post.dominates`
and `Reserve.family_dominates` prove that these envelopes work
uniformly over the returned solutions. `Reserve.family_limits`
proves convergence. This avoids an independence assumption on
the child answers. At other nodes the proof uses the specific
finite laws, retry recurrences and allowances given by the trace.
The endpoint charge includes these recursive envelopes. A RAM
implementation and its exact operation count are outside this model.

### Refinements with output distributions

The four law theorems are in `ModularGame.Outputs.Main`.
See [the output law guide](OUTPUTS.md) for the construction.
Each theorem supplies an actual pair of witnesses with strictly
positive mass at a finite cutoff. The legal traces and the test for
the additive equations hold throughout the support. The limiting
mass on output pairs is one and expected charges obey the bounds
above. The distributional conclusions apply to the refined process.

`Outputs.Law P s E` means that at each outer cutoff `t`,
`E t` is a nonnegative expectation of total mass `s t ≤ 1`
supported on answers satisfying `P`. An interrupted run
contributes zero. `Outputs.Grows` states monotonicity on
nonnegative tests. `Outputs.Settles.limit` gives the limiting
finite distribution once the test values and total mass converge.

`Reserve.Delivery.cut_law` and `Reserve.Delivery.cut_mono`
apply this to a terminal partial matching.
`Outputs.Fourth.check` and `Outputs.Last.check` allow a chosen
legal completion for every such matching. The hierarchy, dense
walk process, template correction and subgroup returns have
analogous output laws. `Outputs.product_law` forms an independent
tuple from the child laws and proves the finite union bound on
failure. `Outputs.product_varies` allows the payoff to depend
on the same cutoff as the laws, with convergence required
only on legal tuples. The scalar existence theorems above have
weaker output specifications than these distributional refinements.

### A common cutoff for every retry

`Outputs.every_fifth` and `Outputs.every_adaptive` prove the
distributional conclusions for every admitted choice of the
conditional processes. `Outputs.fifth_envelope` and
`Outputs.selected_envelope` include comparisons at each finite
cutoff and a nonnegative limiting expected charge.

`Cutoff.fifth` and `Cutoff.adaptive` give the same guarantees
with all inner trade requests capped too. Their conclusions
provide a process for each conditional distribution. The new
process has the same limiting charge and law of returned answers.
`Cutoff.uniform_support` and `Cutoff.adaptive_support` identify
the support of this limit with the union of the capped supports.
The proof of `Cutoff.Persists.support` allows probabilities of
particular outcomes to fall as the cutoff grows.
See [the output laws](OUTPUTS.md) for the restart and composition
arguments.

`InputScan.correct` and `InputScan.top` account for the histogram,
bucket order and threshold. `Cutoff.ordered` includes this scan
and an output record per occurrence. Its charge bound has
coefficient three in place of two. `Cutoff.chairgame` supplies
the corresponding arrangement for displacements in a cyclic group.
`Chairs.multiplicity` proves that it uses each label with exactly
the prescribed count.

`WeightedDepth.root` stratifies every recursive report by level.
It bounds the budget at level $i$ by $2n^{6/5}\Lambda^{26}(7/8)^i$.
The sum of these budgets with weight $i+1$ is bounded by
$128n^{6/5}\Lambda^{26}$, by a finite geometric sum.
`WeightedDepth.fifth_budget` records the resulting bound with
$\Lambda=w^{200}$. `WeightedDepth.chain` gives the sum of orders
on a halving path. Allocation of memory and the implementation
of the group operations still use the arguments in the paper.

## Quantitative witness count

`Matching.insertion_inverse` recovers the old sources after fixing the
output, last occurrence, and first member of the chosen pair of holes.
The second member of that pair is already specified by the output.
`Counting.history_outputs` handles every fixed insertion order. It
counts `n! (n−1)!` legal histories of ordered pairs, proves that every
history yields an ordered witness, and bounds the number compatible
with any one witness by `(n−1)^(n−1)`. The probability interpretation
uses the equal branch counts at each depth. Importing
`ModularGame.Counting` requires only `Reflection`, `Trace`, `Completion`
and `Inverse` from this library. The statement of `witness_count` uses
only standard Mathlib definitions.

`Counting.equiprobable` multiplies the actual conditional probabilities
of successive ordered pairs. `Counting.mass_one` shows that the
terminal histories have total mass one. `Counting.output_probability`
bounds the mass of any event giving one fixed output by the reciprocal
of the witness lower bound, for each fixed order of the first `n−1`
distinct occurrences.

`Counting.zero_count` chooses all entries except one freely and
recovers the missing one by summation. `Counting.total_witnesses`
identifies the pairs consisting of a zero-sum list and one of its
witnesses with the pairs of permutations. The resulting mean count
in `Counting.mean_count` is `(n!)²/n^(n−1)`. Its ratio to the lower
bound is `n (1−1/n)^(n−1)` for `n ≥ 2` by `Counting.mean_ratio`.
The ratio divided by `n` tends to `1/e` by `Counting.mean_ratio_limit`.

`Counting.cayley` is the matrix with entry `X (u+v)` over
`MvPolynomial G ℕ`. `Counting.permanent_identity` equates the
witness count to the coefficient in the Mathlib matrix permanent
times the product of the factorials of the multiplicities. The
bijection `Counting.decompose` records the chosen row for each
column, then assigns each occurrence to a column. `Counting.families`
separates these assignments by value. For an arbitrary exponent
vector `m`, `Counting.support_iff` proves that a monomial occurs
exactly when its degree is `n` and its group-weighted sum vanishes.
`Counting.coefficient_lower` proves the lower bound with cleared
denominators for all such vectors with `n ≥ 2`. For distinct labels
`Counting.distinct_coeff` removes the factorial factor and
`Counting.triples` counts the additive triples when the third
permutation is allowed to vary. The asymptotic result attributed
to Eberhard in the paper is external.

## Deterministic proof and charge model

`Matching.Exec` charges one unit per successful predecessor lookup. Each
insertion also encounters one final empty slot. The recursive judgments
record admissible choices and actual state transitions.

The elementary deterministic charge is
`n + k² + batches·(n + k·levels + k) + insertions·(k+1) + pathWork`
per block and `n + remaining + pathWork` for the final tail.
`prefix_formula` reduces a prefix query to a pair table. `Scan.count`
uses five possible incidences because the ordered representation
distinguishes the two positions of a hole. `Rounds.block` pays for each
block via `potential n m = n √m − n²/m`. The cyclic proof uses ordinary
integer representatives. For finite groups, `Cells.small_sumset` and
`Cells.choose` establish the window bounds used by `finite_windows`
and `Dense.finite_windows`.

`Ranked.elementary` joins the ranked bisection and the deterministic
schedule for a finite abelian group. One ladder supports the entire
run. The table stores the ranks of negated sums of ordered pairs,
so a reflected interval directly answers each prefix query.
`Ranked.Planned.target` proves the selected rank is the one required
for the batch. `Ranked.Run.complete` charges ladder preparation,
the schedule and the prefix reads. `Ranked.digitPass` generates the
cuts for a query. `Ranked.Planned.generated` bounds the allowance
for generating and reading the queries by $122880n$ per bisection.
`Ranked.Passes.generated_budget` includes the scans for surviving
partners and updates of the pair table, all within a constant
multiple of the block charge.

The faster construction has the following parts.

* `Levels.reserve` chooses an ordered prefix, controlling multiplicity
  at every relevant prefix. `Assembly.construct` combines dense
  selection or blending, repair, and sparse completion.
* `Dense.realize` proves the dense batch schedule and its aggregate
  charge. `Dense.part_query` justifies selecting a part to scan when
  supplied with disjoint spans covering the relevant candidates.
  `Dense.charge` counts table widths, part queries, scans and path work.
* `Blend.compress`, `Blend.line_exists`, `Blend.balanced`, and
  `Blend.merge` prove the rational rounding and repair argument.
  `Blend.build` constructs a trace missing at most
  `30 L (⌊log₂ n⌋+1)` occurrences when the support size is below `L`.
  It charges a linear scan at each tree node, the fourth power of the
  support size at each internal node, and a final scan for attaching
  occurrences. The total is at most `2 n L + 2 L⁴`.
  The construction uses the actual displacement of a repaired edge
  and bounds total shortage on the required colours. A repair can
  supply a useful colour. The text marks repaired edges as dummy.
* `Blend.Build.bounded` recovers an integer tableau trace at each
  merge. `Blend.Pivot.first` permits a pivot at time zero. Every
  step of `Blend.Pivot.Steps` processes one new column. Nonbasic
  coordinates are untouched or at bounds. `Tableau.pivot_det`,
  `Tableau.pivot_row` and `Tableau.pivot_quot` prove the fraction-free
  update formulas and exactness of division.
  `Blend.Pivot.State.denominator` shows that one determinant factor
  per level suffices. `Blend.Pivot.State.bits`, `Blend.Pivot.Code.cross`
  and `Blend.Pivot.Code.update` bound stored numbers, comparisons and
  updates. `Blend.Pivot.balanced` passes these bounds through all dyadic
  levels, and `Blend.Pivot.merge` performs the repair. The times of
  large integer operations and the implementation of the tableaux
  remain arguments in the paper.
* `Matching.Pairing.image` and `Matching.Pairing.change` identify the
  starts as translates of unused destinations and bound the work of
  reversing any subset. `Energy.prepare` produces a half-size set with
  both energy bounds. `Sparse.extract`, `Sparse.round_exists`, and
  `Sparse.complete` prove batch extraction, halving and completion.
  They use the safe threshold `8192 b`, where `b = ⌈m/L⌉`, and clip the
  score at zero. The proof includes energy increments, table updates,
  adaptive potential bounds, and a reduction to convolution.
  `Sparse.roundCharge` counts
  `n + m² + (groups+batches)·n + batches·m² + pathWork`.
* `fast_cost` combines all charges. The polylogarithmic factors of
  arithmetic and convolution lie outside these finite charges.

## Group order and exact convolution

`Convolution.ladder` builds an order by adjoining one cyclic
quotient at a time. The chain need not split as a product.
`Convolution.Ladder.sizes` bounds its height by log₂ of the
group order and the sum of all subgroup orders by `2n−1`.
`Convolution.Ladder.rank_entry` gives the rank of an element
from its highest digit and the rank of its lower digits.

For any such order and integer `1 ≤ u ≤ n`, `Ranks.partition`
produces a partition into at most `u` intervals at a common
level. All parts use the same subgroup and generator.
`Ranks.Plan.part_size` bounds their sizes by `4n/u`.
`Ranks.Plan.pair_budget` and `Ranks.Plan.triple_budget`
bound sumsets by `8n/(u+1)` and `12n/(u+1)`. The sums are
themselves cells, which `Ranks.Level.bands` describes by
two disjoint, possibly empty, intervals. This includes the case
of wraparound. The proof of `Ranks.dense_windows` applies
the partition to both input occurrences and holes.

`Ranks.tiling_log` partitions any rank interval into at most
`4w+1` cells when `n ≤ 2^w`. The certificate recursively
concatenates adjacent intervals, counting each whole coset once.
`Ranks.reflected_log` decomposes the reflection of any rank
interval into at most `12w+1` disjoint intervals when `n ≤ 2^w`.
Its proof follows the boundary of each of the two rank prefixes
through the digits. At each level only one lower-digit reflection
is required per prefix. `Ranks.span_disjoint`, `Ranks.span_cover`,
`Ranks.span_reflect` and `Ranks.query` apply this representation
to the dense pair search. A scan examines at most `⌈|S|/B⌉`
candidates in the selected span when `1 ≤ B ≤ |S|`.

`Convolution.exact_convolution` proves exact integer convolution
for orders up to `2n` and input magnitudes up to `n^A`.
With `4n ≤ 2^w` the sufficient precision is `(2A+14) w²`.
The conclusion includes the rounded integer identity, the number
of slots in the packed products, and their total bit volume.
`Convolution.packed_exact` establishes the packed multiplication
identity. `Convolution.root_word` justifies the root approximation,
and `Convolution.Step.prepare_digits` and
`Convolution.Step.next_code` justify character addressing.

`Ranks.Plan.convolution` applies `Convolution.cell_convolution`
inside a chosen part. It uses at most `8n/u` auxiliary group
elements and `1152 w n/u` product slots. Folding handles
collisions between output keys. `Ranks.local_table` subtracts
the diagonal for the actual ordered pair queries, including in
groups with 2-torsion. These statements count abstract operations
and data sizes. They leave the machine costs of multiplication,
sorting and lookup to the implementation analysis.

## Frequent values and adaptive halving

`Hierarchy.frequent_abelian` applies to every zero-sum input, every
integer `h` with `n < 2^h`, and every set `Y` of at most `L` labels
whose total multiplicity times `L` is at least `n`.
`Hierarchy.frequent_half` derives a suitable subset when `L ≥ 2` and
at least half the input entries belong to labels with multiplicity
at least `n/L²`. A `Hierarchy.Construction` includes the actual
frequencies, initial translation, limiting mean and truncated means,
truncated success probabilities, and a particular successful execution
producing the two ordered permutations. The rest of this section uses
names relative to `ModularGame.Hierarchy`.

* `Profile.deficits` supplies the prescribed deficit occurrences.
  `Limit.abundance` proves both integer active-mass bounds for
  `r = ⌈e/(3L)⌉ ≥ 2` in the preliminary and halving phases.
  `visit_total`, `backward` and `unique_origin` handle all starts of
  the resulting walks.
* `Degree.split` uses Hall's theorem and padding to split a balanced
  directed multigraph of maximum degree two into two partial
  permutations. A node passes a path that may carry disjoint cycles.
  Adding the formal end-to-start arc gives a partial permutation.
  `merge` applies the split to the combined child arcs with one formal
  arc closing the parent. The side containing that arc continues upward
  after its removal. The other side forms a closed update.
  `canonical_eq` proves that a fixed choice at every merge can
  be recomputed using only the vertices of the current segment.
* `Build.account` proves conservation for arbitrary nonnegative integer
  step weights. `Plan.Valid.locality` bounds a packet's indices by a
  single dyadic segment. `Plan.Valid.unique` proves uniqueness of its
  assignment or the unassigned outcome for every time and start.
  `Plan.Valid.uniform` identifies the weighted law exactly with the
  independent uniform draws of time, active vertex and inspection ticket.
* `legal_update` retains all steps with occupied heads. It also deletes
  an edge at the initial tail when needed. This removes at most one
  extra edge at a root and none at a closed batch. The operation
  preserves a completing permutation outside touched vertices and
  decreases the total excess by at least `min(w,r)` for a block with
  `w` visits. An individual deletion handles `r = 1`.
* With `k = ⌊log₂ D⌋+1`, `Plan.Valid.gain` proves that the expected
  decrease is at least `1/(192 (k+2)²)`. This choice of height includes
  an extra level at powers of two. The trial charge is `L` plus
  `(k+2) 2^i` for each inspected level `i`. The discrete inspection
  ticket has `e 2^(k+1)` equally likely values. `Rule.bound` relates
  the expected charge to the expected decrease. `Rule.failed` proves
  that retries begin with the state unchanged.
* `Process.tends` proves the two limits by allowing at most `t` retries
  at every node and letting `t` tend to infinity. The recursion includes
  the actual ticket-dependent charges on failed attempts.
  `Process.bound` uses two harmonic credits to pay for work and for
  holes. It includes `nh` setup units per phase and a final bound of
  `n` per remaining hole. The final trim may remove one additional
  edge so the single-insertion lemma always has a last hole.
  `Process.route` selects a complete execution with charge at most
  the limiting mean. `Route.result` verifies every complete execution.

The hierarchy proof works with finite mathematical choices for deficit
lists, splits, partial permutations and packet updates. It charges their
inspection by segment length and height. It does not construct an
executable data structure or prove the number of machine operations
needed to recover the packet, update inverse indices or split a graph.

## Randomized construction lemmas

`Matching.Routing.simultaneous` realizes a family of compatible walks
from distinct holes with distinct partner holes and a common reflection.
The occurrence identifiers of exchanged slots stay fixed as their label
function changes. First the exchanges preserve the occupied destinations.
An ordinary reflection batch then uses the newly freed last sources.
`Matching.Routing.trail_work` bounds the total list length under simplicity
and disjointness. The family of walks and the new label function are inputs.

`MixingJoint.distribution` proves the simultaneous statement about
the holes. Here $w=\lceil\log_2(2n)\rceil$ and the experiment takes
$16mw$ steps. The law records the reversed paths, all their starting
vertices in order, and the number of old arcs traversed. The vertex
tuple has the uniform product law. The expected number of steps plus
old arcs is at most $32nw$. With probability at least $1-n^{-6}$
the samples contain the final holes, every nontrivial character sum
has magnitude at most $50\sqrt{mw}$, and for $m\le 2\sqrt n$ all
nonzero overlaps are at most $8192w^2$. The next lemmas give the
marginals and estimates used in the other processes.

`Mixing.forecast` evaluates exact finite averages for repeated random
reflections and hole choices. With `m > 0` holes, `j` steps, and
`b = m exp(−j/m)`, the following estimates hold for the actual flips.

* `Mixing.marginal`, `Mixing.drift`, and `Mixing.cost_bound` prove
  uniformity of the new hole, the score drift, and expected work at
  most `j (n−m)/m` successful lookups.
* `Mixing.two_tail` bounds the probability that the absolute sum of a
  fixed real mean-zero test function in `[−1,1]` exceeds `b+a` by
  `2 exp(−a²/(18m))`. `Mixing.flat` applies a union bound to a finite
  family. Real and imaginary parts of nontrivial characters are intended
  examples. `Endpoints.spectral_tail` instantiates these functions for
  the nontrivial complex characters and bounds the largest coefficient.
* `Mixing.increasing` compares any increasing event with the event on
  the set of `j` independent uniform samples, adding at most `b`.
  `Mixing.peak` proves the single-coordinate weighted peak estimate.
* `Mixing.difference` bounds the probability of at least `L` ordered
  pairs with a fixed nonzero difference by `b + exp(−L/2 + 2j²/n)`.
  `Mixing.difference_set` handles a prescribed set of nonzero differences
  using a degree threshold. `Mixing.weighted` gives the more general
  version with weights in `[0,1]`. These proofs use exponential moments
  of incident weights.

### Endpoint packing

`Endpoints.parseval`, `parseval_pairs` and `second_moment` use finite
character orthogonality to bound the number of ordered conflicts for
each resource. `extra_pairs` controls additional conflicts using overlaps.
The global estimate and size guarantee appear in `Endpoints.pack_resources`.
The parameter `r` is any positive integer satisfying its explicit budget
inequality, using either the sum of simultaneous extra conflicts or the
estimate from `extra_pairs`.

`Endpoints.axes_draws` proves that at least half the ordered draws of
an endpoint and partner yield a suitable common reflection.
`Endpoints.prefix_probability` proves that at least three quarters of
uniform fixed-size prefixes have few conflicts. The analysis treats
a prefix as an unordered subset. `Endpoints.packed_size` applies to
any greedy scan of a good prefix on a suitable reflection. The scan
can be extended to the full eligible set. The conflict relation uses
ordered pairs and is symmetric. The hypotheses on resources and extra
conflicts must be checked in each application.

### Flow network

`Flow.Ball.symmetric` proves the boundary estimate for every extending
permutation and sums of differences of allowed moves. `Flow.one_step`
bounds a single convolution, and `Flow.dyadic_cost` derives the per-level
rate from peak, growth and radius inequalities. Given a chain of kernels
with those bounds, a last peak at most `L` and at most `L` levels,
`Flow.Chain.flowcut` proves the simultaneous bound
`L |A| + 4 R L³ |∂A|`. Here `L` absorbs the logarithmic constants.
`Flow.Chain.cutCost_ge` computes a lower bound for the actual capacity
of every cut in the split network given the supply and capacity inequalities.

`Flow.small_moves` constructs at most `4j+1` allowed values when
`n < 2^j`. The finite set `Flow.reach D` contains all sums of differences
of elements of `D`. The ball-growth proof uses shifts of a seed ball
to cover each scale. `Flow.cascade_exists` constructs the kernels before
the holes are randomized. `Flow.random_cut` combines these kernels with
the peak estimates for every cut and every extending permutation.

`Flow.Network.circulation` proves the integral cut criterion by applying
Hall's marriage theorem to capacity units. The expansion is an existence
argument. `Flow.Split.integral` specializes it to the split network, with
a required return arc recording the flow value. `Flow.Split.integral_tail`
gives the following probability bound for failure of full integral flow
for any permutation after `p` random flips.

```text
(j+1) n [m exp(−p/m) + exp(−L + 2pQ/n)]
```

The hypotheses include a nonempty allowed set of size `d`, a target
scale `d ≤ Q ≤ |reach D|`, `R d ≤ 2Q`, `L ≥ 3(4j+1)`, exit capacity
`B ≥ 2L`, and gate capacity `C ≥ B + 4R(2L)³`. The integral flow
has value `m R d`.

### From integral flow to a selected family of paths

`Flow.Split.Balance.decompose` converts an integral flow into a
multiset of walks, one for each supply unit. Among the decompositions
respecting the capacities, one of minimum length has simple paths and
an endpoint at every visited destination. `Flow.Split.Full.short`
retains at least three quarters of the units with at most `4C`
visits each. The retained paths have at most `B` terminals and `C`
visits at each destination. Their sum of squared visit counts is at
most `F C²`, where `F = m R d`. `Flow.Split.short_tail` transfers the
integral flow probability bound.

`Append.allocate` assigns a starting hole and initial value to each
retained path. `Append.collision_sum` and `Append.score_sum` give
exact bounds over independent uniform final labels, for endpoint
collisions and the simultaneous eligibility of path conflicts.
`Append.success` and `Append.support_size` turn these into bounds
on at least half the drawings. `Append.selection` selects distinct
endpoints, reserves partner holes, applies the packing lemma and
produces a compatible family. `Append.Choice.disjoint` certifies
that no two selected paths visit a common destination.

`Append.packed_tail` combines these steps. The squared Fourier cap
`A`, overlap threshold `K`, and integer rate `r` must satisfy the
explicit hypotheses, including `Append.Enough`. Except with
probability at most `Append.totalError` over the flips, every
extending permutation admits such short paths and assignments, with
at least half the independent final-label drawings admitting a
compatible family of size at least

```text
m F / [8448 n (1+B) (1+4r)].
```

This statement quantifies existence conditional on a drawing. The
probabilities of finding an axis and passing a greedy-prefix test
appear in separate theorems.

### Applying the paths to the current matching

`Flow.Split.patch_exists` stops a walk at the first unoccupied
destination, or frees its terminal source when all destinations are
occupied. For a compatible family, `Flow.Split.Family.injective`
proves the patches have distinct sources and leave the needed partner
holes free. `Flow.Split.Family.close` closes the remaining walks using
a shared reflection. It produces a valid matching, gaining one edge
per path, with at most `n` old arcs traversed in the closing batch.

`Flow.Split.Family.actual` returns a valid matching on the original
occurrence set. Old labels off the patches keep their occurrence
indices. For `j` paths the update needs at most `j (4C+1)` fresh
occurrences, all from an unused reserve. `Append.Choice.progress`
first truncates the number of selected paths at a given cap `b`.
It suffices that each value in `D` has `b (4C+1)` reserved copies.

`Append.prepared_tail` combines the random flips, short paths,
independent-label experiment, cap, and actual updates when
`d ≤ Q`. Its error bound is `Append.totalError`. Each prepared
state admits plans on which at least half the final-label drawings
have compatible selections attaining the previous lower bound,
capped at `b`. This is an existence statement for the successful
drawings. `Append.success_rate` proves that any continuation
succeeding with conditional probability at least one half on prepared
states has overall success probability at least half of one minus
the error bound. `Append.progress_of_tail` gives the existence of
a matching with the stated progress whenever the preparation failure
probability is less than one.

### Direct insertions for many available labels

`Direct.selection` treats the starting hole and the new label as
two separate resources. `Direct.high_tail` bounds the probability
that some endpoint has more than `K` representations, and
`Direct.execute` uses each new label at most once without removing
any old occurrence. `Direct.subset_tail` first chooses a fixed
subset of `Q` labels when `Q ≤ d`. Except with probability at most
`Direct.totalError` over the flips, there exists a batch gaining at
least `m² Q / [1536 n K (1+4r)]` edges, capped at `b`, under
the hypotheses on the Fourier cap and `Direct.Enough`.

### Quantitative one-batch theorem

`Few.batch` covers both cases with all the inequalities on the
parameters discharged. Put `L = ⌈n^(1/4)⌉ ≥ 32`, `u = ⌈n/L²⌉`,
`Q = ⌈u L / m⌉`, and `b = ⌈m/L⌉`. The integer `w` is at least
16 with `n < 2^w`. The hypotheses are `2L < m ≤ u` holes in a
valid partial matching, an allowed set `D` of size `d ≥ L` with
`|reach D| ≥ u`, and an unused reserve. Each allowed value needs
at least `b ⌈Q/d⌉ w¹⁰` copies when `d ≤ Q`, or one when `d > Q`.
`Few.rounded` derives the scale inequalities from the rounded fourth
root and the ceiling defining `u`.

A subset of `D` is fixed in advance. After `16 m w` random flips,
the probability that the resulting matching lacks the corresponding
plan is at most one half. In the flow case this plan has the
independent-label guarantee of `Append.prepared_tail`. In the direct
case it supplies a disjoint reflection batch. Every valid prepared
state reachable this way permits a gain `j` satisfying

```text
m ≤ 2^114 w¹⁰ L j,      j ≤ b.
```

All fresh occurrences are taken from the reserve. Their number is
at most `j ⌈Q/d⌉ w¹⁰` in the flow case. In the direct case exactly
`j` occurrences are used with distinct labels. `Few.batch_exists`
eliminates the probabilistic hypotheses and gives the existence of
a new valid matching with this progress and usage. The constants are
conservative. Neither theorem implements a search for the plan.

### Finding the reserve

`Few.initial_reserve` assumes at most `u` distinct input values.
For `T = 8 u w¹¹`, put `P = 2(4T+u) + 2w(T+1)`. The theorem
constructs a reserve of between `u` and `P` occurrences satisfying
`Few.Stock`, or certifies that all but at most `2u + 16Tw + P`
occurrences are concentrated on at most `2L` values or in one
coset of a subgroup of order less than `u`. The rank argument is
in `Few.pick` and `Few.outside_few`. The proof of robustness
in `Few.gather` selects short lists from disjoint sets of indices.

### From a supplied reserve to the final interval

Let `T = 8 u w¹¹`. `Few.Stock` specifies a reserve on a set of
`k` labels, with `2L ≤ k ≤ u`. It includes a baseline of
`2 ⌈4T/k⌉` copies for each label and a disjoint part whose label
differences generate a subgroup of order at least `u` after any
`T` deletions. `Few.robust_of_lists` derives the latter property from
`T+1` disjoint lists each generating a sufficiently large subgroup.
`Few.Stock.ready` proves that the labels still having at least
`⌈4T/k⌉` copies satisfy the one-batch hypotheses.

`Few.successful` combines the failure probability and expected
preparation work for the same random process. It gives a sequence
of actual flips attaining the plan with at most `64 n w` successful
lookups. `Few.Stock.run` starts with `u` holes and a disjoint
supplied reserve. It constructs a trace ending with between `L` and
`2L` holes using at most `T` reserve entries, even though no removed
occurrence goes back into the reserve. The number of successful
batches is at most `2^115 L w¹¹`. The bound on lookups in this
trace counts preparation only. Each step contains the corresponding
probability guarantee and an admissible matching update. These
existence and accounting theorems do not give an expected time
bound for all of the operations in a trial.

### Trading and retiring excess occurrences

`Trade.exchange` proves that deleting an eligible occurrence can
only shorten the path from the specified start. Reversing the
shortened path and placing the new label gives a valid matching of
the same size. `Trade.count` and `Trade.each` count accepting
reflection and hole samples exactly. There are `m a` accepting
samples when `a` occurrences are eligible, with `m` samples for
each eligible occurrence. `Trade.mean_cost` bounds the ratio of
total charge to accepting sample count by `n²/(m a)`. The charge
is one per sample plus the original path length on accepted samples.

`Retire.padding` distributes `B` temporary labels using integer
upper quotas. If `s` bounds the support size, each value receives at
most `(3B+2s)/n` times its multiplicity in extra copies. The proof
permits padding from any subset carrying at least five sixths of the
original mass. `Retire.distribute` instead allows any set carrying
a third when each of its frequencies is at least `n/(2s)`.
`Retire.total` constructs a sequence of exchanges eliminating all
excess with charge at most `2 n (3B+2s) w/L` when `m ≥ L`. The
proof uses an inexpensive accepting sample at each step.
`Retire.finish` restores the original occurrence indices and gives
ordered permutation witnesses by single insertions and the sum test.

`Retry.limit` proves the exact limiting mean for repeat-until-accepted
sampling with a fee per draw and a payoff on acceptance. `Trade.bijection`
and `Trade.retry` reindex the exchange experiment using independent
uniform choices of a reflection and a vacant destination. Eligibility
in this representation can be tested before following the path.
`Trade.uniform_limit` proves that each eligible occurrence has limiting
selection probability `1/a`.

`Retire.Plan.expected` applies to every adaptive choice of the next
deficit in the specified exchange procedure. Its charge includes one
unit for every draw, rejected or accepted, and the original path
length on each acceptance. `Retire.Limited` caps the number of draws
per exchange at a common integer `t` and aborts on exhausting that cap.
`Retire.retirement_limit` proves that as `t` tends to infinity the
probability of completing all exchanges tends to one, and their mean
charge tends to a limit bounded by `2 n H w/m`. Here `m > 0` is the
fixed number of holes and each initial excess count is at most `H/n`
times the corresponding original count. For a padded list,
`Retire.finish_limit` specializes to `H = 3B+2s` and gives a completion
to ordered witnesses after every successful correction trace. The
final single insertions use at most `m n` additional lookups.

`Few.after_prefix` combines these theorems starting from any valid
matching of the augmented list outside the reserve. `Few.construction`
gives a complete trace of this kind or the concentration alternative.
It invokes elementary existence for the initial list, with no fast
charge attached to that invocation.

### Long initial lists

`Block.realize` handles a list of length `n−b` with `S` distinct
labels and no sum restriction. Its explicit hypotheses are
`b ≥ 4`, `L ≥ 1`, `A ≥ 1`, `n ≤ A L b²`, `n ≤ A max(b,S) L²`,
`w ≥ 16` and `n < 2^w`. It includes the layer cutoff, the initial
pair or blend trace, and at most `8w` subsequent blocks.
`Block.totalCost` equals

    L n + Blend.repairCost n L + 8w (64 n w + 2048 n w² A L).

Here `Blend.repairCost n L` is the blend tree charge
`2nL + 2L⁴` plus `30L(⌊log₂ n⌋+1)n` to repair exceptions.
`Few.fast_prefix` applies this result to the augmented list outside
the supplied reserve with `b = u` and `A = 1`.

`Block.expectation` separately proves an unconditional expected
bound on the path work of one block. It uses `16 m w` random flips,
then samples the remaining indices without replacement, each time
drawing two distinct unused members of the mixed hole set and
discarding both. No test of the peak is needed.
If a block of at most `m/4` indices has multiplicities at most
`B ≥ 1`, with `B n ≤ r m²` and `r ≥ 1`, the total expected number
of successful lookups is at most `16 n w + 1024 n w² r + 1`.
`Block.rare` bounds the peak failure probability by `1/n²`.
`Block.Available.child` proves that every draw in the recursion is
legal and gives an actual insertion. The corresponding selected
trace in `Block.run` incurs no failure penalty.

### Concentration and the few-value bound

`Matching.Sample.bound` is a uniform-pair expectation theorem for any
partial list with a common upper bound on its path lengths.
`Matching.Walk.cosets` confines a path to two cosets when all current
labels lie in one translate of a subgroup of order `s`. For
`s ≤ L²` and `1 ≤ L ≤ n`, `Matching.Sample.coset_bound` gives
expected cost at most `5 n L` for the whole partial list. The proof
switches to the absolute bound `2s` at `⌈n/L⌉` holes. All insertions
are global.

`Few.padded_core` provides the augmented list in the concentration
cases. `Few.direct_solution` uses blending for a core with at most
`2L` values and uniform pairs in the small-coset case. Both paths
then retire all extra labels. `Few.supplied_solution` handles the
other branch using `Block.realize` for its prefix. `Few.few_bound`
joins these branches and proves the bounds in the table for all
positive orders, including the small-order fallback. The branch
certificates are defined in `Few.Run`. Their work counter adds the
initial-list charge, the preparation lookups, the exchange charge
and the final single-insertion lookups. The count of successful
batches is separate. Its use to estimate the computation required
within each batch is external to this theorem.

### Collecting owner records

`Many.point` and `Many.stability` apply to a uniform reflection
and a uniform end from any available set of at least `m/2` holes.
For a fixed label and a fixed source, at most `2m` draws make
that source the owner of the destination prescribed by the newly
freed hole and label. At most `n` draws change the record at a
specified destination. These are conditional probability bounds of
`4/n` and `2/m`.

With `a = |X|`, `b = |Y|`, let `Δ` bound each nonzero translate
overlap of `Y`. The histogram counts all recorded owner-plus-label
sums using a second label from `Y`. It includes records that later
become stale and omits the free symbol. `Many.row_energy` and
`Many.step_energy` bound the collisions within and between rows.
After `k` collections, `Many.State.probability` bounds the probability
of failure of the following simultaneous guarantees by one half.

* At most `k a / 4` records are stale.
* The reversals cost at most `n` successful lookups.
* The sum of squared counts is at most
  `10 k [a (b + a Δ) + 8 k (ab)²/n]`.

Here `40k ≤ m`, `k,a,b` are positive, and a fixed protected subset
of at most `m/4` holes stays free. `Many.State.collect` also provides
an actual history achieving all three guarantees.

### Two-step batches and the many-value bound

`Many.immediate` packs distinct starts, labels and destinations if
at least one quarter of the records are current and free. Otherwise
the preceding guarantees give at least `k B / 2` valid triples
`(t,x,y)`, where `B = ab`. For the four resources `t,x,y,t+x`
assume that each value has at most `B` preimages, and that endpoint
energy is at most `W k B²/Q` for positive integers `W,Q`.
`Many.Prune.available` proves that at least `k B / 4` triples avoid
used endpoints and resources saturated at load `Q`, as long as
the selected count `e` satisfies `64 W e ≤ k Q`.
`Many.Prune.select` and `Many.Prune.place` select distinct endpoints
and apply the four-resource Fourier packing theorem. `Many.Layer.apply`
installs the first labels at the chosen destinations. For the occupied
case `Many.walk_transfer` inserts the second labels by a disjoint
reflection batch, using the released sources and protected holes.

`Many.batch` uses `Q = ⌈n/(64 m L)⌉`, `k = ⌊m/64⌋`, and
`⌊m/4⌋` protected partners. Under `Many.Phase`, `Many.Pools` and
`Many.Broad` it obtains a gain `j` satisfying
`j ≤ m−L` and `m ≤ 2^70 w² L j`, with at most `66 n w`
successful lookups for preparation, collection and closing insertions.
Each pool loses at most `j` entries.

`Many.Spread.average` bounds the one-step conditional growth of
the sum of `exp(overlap/2)` over nonzero differences. For a pool of
size at most `p` and point probabilities at most `C/D`, the growth
factor is at most `exp(4Cp/D)`. `Many.Spread.sample` uses this to
select `p` labels out of `S ≥ 2p` with
`Δ ≤ (2 S w + 16p²)/S`. For light occurrences, `Many.Refresh.supply`
and `Many.Refresh.cap` show that at least one twentieth of the draws
remain after requiring eligibility and path length at most `20 n/m`.
Each label then has conditional probability at most `40/L²` under
the hypotheses of `Many.Refresh.Rich`. `Many.Refresh.pools`
constructs two disjoint pools of `⌊m/4⌋` indices, using at most
`10 n` successful lookups on the selected exchanges.

`Many.start` takes `u = ⌈n/L²⌉`, at least `u` distinct values,
and `b = L(⌊√L⌋+1)` initial holes. If at least one fifth of the
input occurrences have multiplicity at most `u`, the construction
refreshes both pools at each batch. Otherwise it reserves one
occurrence of each of `8b` distinct values in two fixed pools, and
uses `7b` temporary heavy labels. `Many.Start.realize` uses a prefix
of length `n−b`. `Many.run` ends at exactly `L` holes after at most
`2^71 L w³` successful batches and `2^78 n L w⁴` recorded lookups
for refreshes, preparation, collection and closing insertions.
`Many.solution` includes the prefix and retirement charges and the
last single insertions.

`quarter_abelian` joins this proof to `Few.few_bound` at the
support threshold `u`, with an elementary fallback for `L ≤ 2^20`.
`Quarter` records which construction produces the witness.

### Geometric continuation and smoothing

The namespace `Smooth` uses real matrices, acting on row distributions
and column tests. For any doubly stochastic transition matrix `P`
and real `J ≥ 0`, define

    A = (I + J (I−P))⁻¹
    B = I + (J/2) (I−PᵀP).

`Smooth.Bi.inverse` proves that both `A` and `B⁻¹` are doubly
stochastic. `Smooth.Bi.geometric` identifies `A` entrywise with the
geometric series for a number of steps of mean `J`.
`Smooth.Bi.comparison` proves `‖vA‖² ≤ v B⁻¹ vᵀ` for every real row.
For `P(i,j) = μ(j−σ⁻¹(i))`, `Smooth.gram_fixed` proves that `PᵀP`
is independent of the permutation `σ`. `Smooth.comparison_append`
also allows clipping the input to a smaller nonnegative vector and
appending a further doubly stochastic transition.

For generator lists, `Smooth.generator` uses an initial subprobability
`v` satisfying `d ‖v‖² ≤ R` with `R ≥ 1`. Every set of labels
retaining all but `1/(16w)` mass under `μ` must have at least `d/2`
differences generating a subgroup of order at least `H`.
When `1 ≤ d ≤ H ≤ 2^w` and `J d² ≥ w² H²`, the result is
`v B⁻¹ vᵀ ≤ 41474 R/H`. The proof translates a test on balls of
differences and smooths dyadically, paying a fixed fee at each level.
`Smooth.mixture_robust` verifies the support hypothesis for the equal
mixture of a sparse pool and a uniform choice among generator list
entries under the stated size, overlap and deletion bounds.

`Smooth.Bi.light` proves the separate estimate
`v B⁻¹ vᵀ ≤ (2/J) ‖v‖² + ‖P vᵀ‖²` for `J > 0`.
`Smooth.light` uses weighted Parseval when the squared Fourier
distance at every character between `μ` and a reference law with
atoms at most `1/H` is bounded by `a`. For `‖v‖² ≤ b` it obtains
`v B⁻¹ vᵀ ≤ (2/J + 2a)b + 2/H`.

`Smooth.expectation` takes any fixed doubly stochastic matrix `K`.
If the quadratic form on each normalized row of owner records is at
most `b`, the form on their sum has mean at most `k(b+8k/n)` after
`k` collections. `Smooth.generator_probability` and
`Smooth.light_probability` apply the two estimates above. Except
with probability at most `3/5`, the earlier collection guarantees
hold and the final squared norm is at most `10 k (b+8k/n)`.
This event works for every completing permutation, every deletion
of records and every appended doubly stochastic transition, all
chosen after collection. These results include the actual random
collection process but condition on the respective pool hypotheses.

### Reflected walks in the extended randomized construction

The initial reflection `h` fixes starts in `h−R`, where `R` consists
of unused destinations. The starts may already be occupied.
`Virtual.marks_card` bounds the number of source holes whose paths
encounter a given set of vertices by its cardinality. A family of
walks marks the holes reached in this way by its source vertices.
In `Virtual.Family`, every selected partner avoids all those marks.

`Virtual.Family.cut_valid` deletes the old arcs touched by the walks.
`Virtual.Family.opened` reorients disjoint paths. The subsequent
restoration preserves protected partners by `restore_partner` and
leaves every last source free or initial by `restore_vacancy`.
`Virtual.open_half` keeps the larger of the free and occupied groups,
opening the latter if necessary. Finally, `Virtual.two_reflections`
applies an ordinary batch at the second reflection. This realizes at
least half of the proposed gains and charges at most three times
the number of initially assigned occurrences for the three batches
of path operations. The altered old occurrences retain their slot
identifiers and receive new labels. `Virtual.Family.trail_work`
bounds the total length of disjoint simple walks by the number of
initially assigned occurrences.

For any fixed nonnegative matrix `A` with column sums at most `a`
and squared row norms at most `η`, `Smooth.virtual_energy` proves

    mean_h ‖1_{h−R} A‖² ≤ |R|² a²/n + B η

where `B` bounds the squared nontrivial Fourier coefficients of `R`.
`Smooth.uniform_position` proves uniformity at any step for a fixed
sequence of labels as the initial reflection varies.

Suppose there are `e` endpoints and `m` partner holes with squared
Fourier cap `B`. Each endpoint marks at most `b` holes. For each
second reflection count ordered pairs of eligible endpoints such
that the first marks the partner of the second, including self-pairs.
`Marks.variance_bound` bounds the sum of these counts over all
reflections, multiplied by `n`, by `2em·eb + 4Bne`.
`Marks.graph_bound` adds conflicts from resources and charges both
directions of each mark. Under the explicit budget of `Marks.pack`
and `4b ≤ m`, at least half the endpoint and partner draws give a
good axis. There is a greedy packing of size at least
`em/(512 n (1+8r))` avoiding all marks and resource conflicts, where
`r` is the integer parameter of the budget.

### Near-unit Fourier thresholds

`Smooth.Weak.mix` proves a separate generalization for a probability
kernel whose squared Fourier coefficients are at most `1−ε` outside
an exceptional set `E`, for `0 ≤ ε ≤ 1`. After `j` steps with
`n ≤ exp(jε)`, every initial subprobability vector has squared
Euclidean norm at most `(1+|E|)/n`. The step uses an arbitrary fixed
permutation. The exceptional contribution stays independent of
the contraction time.

`Smooth.ball_exceptions` derives the spectral hypothesis from
generator masses. If each member of `S` has probability at least
`1/H` and `16 r² H ε ≤ 1`, then there is an exceptional set with
`|E| |B| ≤ 4n`, where `B` is the ball of sums of `r` differences of
elements of `S`. The proof uses the character variance identity and
Parseval. `Smooth.ball_mix` bounds the final squared norm by `5/|B|`
for a nonempty ball. `Samples.Scale.ball_walk` carries this estimate
through the complete short-walk trial below. It replaces the Fourier
assumption by `Q ≤ K |B|`, `n < 2^u`, `u ≤ w` and `r² H u ≤ w`,
using `4K` as the exception factor in the gain bound.

### Short sampled walks

`Smooth.Exceptions.iterate` bounds the squared row norm after
repeated steps through any fixed completing permutation. If at most
`e₀` Fourier coefficients of the label law have magnitude greater
than `2/3`, then after `j` steps with `2^j ≥ n` the bound is
`(1+2e₀)/n`. The first step also has an exact distribution.
`Smooth.reference_exceptions` shows `e₀ H ≤ 9n` when the law is
within `1/3` in Fourier norm of a law with atoms at most `1/H`.

Take a reserve `X` of `a` pending occurrences and `m` unused
destinations. Draw `Q` walks per reflected start and write
`N=mQ`. Each walk uses a packet of `j+1` independent uniform
occurrences, including its closing label. Under a squared Fourier
cap `B` on the unused destinations, `Samples.walk_collisions`
bounds the expected sum of squared endpoint counts by

    N + Q² (m² + B (1+2e₀))/n.

`Samples.walk_loss` bounds the expected discarded fraction by
`(j+1)²/a + jm/n` from repeated occurrences or early visits to
unused destinations. `Samples.simultaneous` bounds the probability
that the maximum load on a source vertex or label exceeds `d` by
`(a+n) exp(2(j+1) max(Q,N/a) − d)`. These estimates average over
actual finite products with a single shared reflection.

If these three bounds are at most `CN`, `1/16`, and `1/8`
respectively, `Samples.walk_success` bounds by `3/8` the probability
of obtaining fewer than `N/(32C)` surviving endpoints or exceeding
a load of `d`. `Samples.reduce` erases loops, retaining the final
source without introducing any new resources. `Samples.Selection.pool`
keeps one proposal per distinct surviving endpoint. Each proposal
has at most `j+1` vertices and `j+1` occurrence indices.

`Samples.short_batch` joins these results to marked packing and both
reflections, assuming the same Fourier cap for source holes. The
remaining numerical conditions include `4(j+1) ≤ m` and the bound

    (d m² + B n) 2(j+1) + 4N m(j+1) + 8B n ≤ n r m.

Outside a set of first-stage draws of probability at most `3/8`,
at least half the endpoint and partner draws give a second reflection
admitting a batch for any desired limit `l`. A successful batch
selects at most `l` walks and gains `g` placements where

    2g ≥ l   or   32768 C n (1+8r) g ≥ N m.

`Virtual.Chosen.realize` proves validity for the original occurrence
labels, including repeated values. It specifies the exact set
of outgoing and incoming occurrences, and charges at most
`3(n−m)` successful path lookups.

### Joint preparation, greedy order and retries

`Matching.Dual.flip` shows that reversing a path induces the
corresponding reversal on the inverse matching. Its terminal hole
is the unused destination specified by the original path's start.
`Mixing.dual_forecast` lifts this correspondence to every statistic
of the final vacancy set after random reversals. In
`Samples.preparation`, for `w ≥ 16` and `n < 2^w`, after `16mw`
random flips both sides have squared Fourier cap `4096mw` except
with probability at most `1/8`.

`Samples.uniform_prefix` shows that the image of any fixed set of
positions under the uniform ordering is a uniform subset of that
size. For each good second reflection, `Samples.order_good` gives
probability at least `3/4` of a good first segment.
`Samples.Candidates.ordered` verifies successful realization for
every greedy scan with that segment, preserving the gain guarantee
under arbitrary truncation to the requested limit.

`Samples.Policy.success` gives probability at least `105/512` for the
joint event over preparation, first reflection, packets, second
reflection and greedy order. It holds for every permitted policy
for choosing the completion and the packet representing each
endpoint. In particular `Samples.Scale.short_walk` takes

    2L ≤ m,   m²L ≤ 4n,   Q = ⌈n/(mL)⌉,   j = 16w,
    m ≤ A |X|,   |X| ≤ n,   L ≥ 32768 A w²,   A ≥ 1,
    Q e₀ ≤ K n,   w ≥ 16,   n < 2^w.

It discharges all the numerical assumptions above. Here
`e₀` is the size of the exceptional set in the Fourier hypothesis.
With limit `l`, `Samples.Scale.gain_bound` gives

    min(L l, m) ≤ 2^51 (A+1) (K+1) w³ L g.

Restarting each failed trial independently from the original
matching has limiting success probability one. The certified
expected charge until success is at most `180nw`. This counts
preparation path lookups, `mQ(j+1)` sampled occurrences per attempt,
and an allowance of `3n` lookups for the final path operations even
on failed trials. The restart recurrence uses the same fixed input
and reserve at each attempt. It excludes the cost of obtaining the
reserve, checking auxiliary events, copying the matching and
implementing graph scans.

### Acquiring the pool by exchanges

`Support.acquire` starts with a fixed set `Z` of reference
occurrences and a valid matching with `m` holes. Assume
`16m ≤ |Z|`, `w ≥ 16`, `n < 2^w` and `32768w ≤ d ≤ m`.
Accept an exchange if it returns a currently assigned member of
`Z`, and keep it pending. The `d` accepted exchanges have limiting
expected charge at most `2n²/|Z|`. All attempts and the pre-deletion
path lengths on acceptance count. The incoming occurrence can depend
on the entire history. `Support.Truncated.tends` proves convergence
for these charges and every terminal test.

If the largest multiplicity in `Z` is `F`, the fixed exceptional
set has size at most `256nF/|Z|`. `Support.Sampling.failure` bounds
the chance of a selected pool having any nonexceptional Fourier
coefficient above `1/2` by `4n exp(−d/4096)`.
`Support.Good.robust` gives the `2/3` cutoff for every subpool
of at least nine tenths the size. `Support.Acquisition.retry`
includes acquisition in every repeated walk trial.

For a support of size `S`, take one reference index per value,
`d = ⌊m/4⌋` and `Q = ⌊n/m⌋`. `Support.dense_trial` applies
when `16m ≤ S`, `n ≤ mS`, `131072w² ≤ m`, `512wm ≤ n` and
the above logarithm conditions hold. It gives success probability
at least `1/8` including acquisition and a limiting expected charge
at most `304n²w/S` until success. With a limit of `m−1` selected
walks, `Support.Dense.gain` converts the corresponding successful
batch bound into `m ≤ 2^63 w³ g`.

### Acceptance in the dense and partial walk stages

Both `Support.Stage` and `Partial.Stage` use the kernels in
`Operational.Partial`. Their theorem names start with
`Operational.Early`. After sampling, `scan` rejects an empty
endpoint set. Otherwise `Operational.sweep` draws a uniform
endpoint and partner and scans a uniform permutation of the
remaining endpoints. It checks conflicts only against retained
offers. An empty scan is rejected. For a nonempty scan, `keep`
truncates to at most `m−R` proposals, realizes the two reflections
and obtains the actual gain `g`. Its final test is the integer
predicate `Samples.sufficient`. In full, with
`C = Samples.Scale.moment 256 w` and `r = Samples.Scale.ratio 5 w`, this accepts
whenever either inequality holds.

    m−R ≤ 2g
    m²Q ≤ 32768 C n (1+8r) g

`play_at` discharges the checks used to extend the expectation
operator to unreachable invalid states. `scan_mass` compares the
success rate with the older filtered rate for every experiment.
The predicates `Samples.Candidates` and `Samples.CleanOrder`
appear only in the comparison. `compare` lifts the inequality to
the state after averaging over acquisition and mixing.
`output_law` identifies the actual successful continuation on
this larger event. `retry` proves the same charge bound for each
stage. Thus the later potential argument applies to the actual
successor distribution without any coupling assumption on future
costs after extra accepted batches.
`Kept.paid` and `Kept.samples` bound the work and consumption
of each realization before the gain test, including realizations
that fail it.

There is also a statewise result with a single cutoff for both
retry loops. In `Operational.Early.nested_retry`, cap every
exchange at the same number of draws as the number of walk
trials. An exchange timeout stops that execution. A completed
acquisition with an inadequate batch permits another walk trial.
At each finite cutoff the successful outcomes form a
subprobability law on valid successors. The limiting success
probability is one. The expected charge converges to a value
at most `304n²w/|Z|`. Every test converges to its expectation
under the accepted law. `common_limit` and `common_cost` allow
continuation tests depending on the cutoff. The conditional versions
in `Outputs` use the accepted exchange law inside each walk attempt.
`Operational.Early.CappedDelivery` and `Operational.Early.Paired`
instead keep each acquisition cutoff. `TemplateCut.Coupled`
does the same for correction blocks. The constructors of `Cutoff.Tree`
combine these processes at the same cutoff throughout the recursion.

`Operational.Marked.early` implements the nonempty early scan with
a pass over named resources. `Operational.Marked.packets` bounds
the accesses by $10mQ(j+1)$ even for rejected records.
`Operational.Marked.price` shows that adding these accesses costs
at most a factor eleven. `Operational.flow_and_scan` combines the
routing and comparison budgets in the long phase.

### Expected charge for the complete dense-support construction

`Support.dense_abelian` applies to every zero-sum input, any support
size `S`, and `w ≥ 16` with `n < 2^w`. Starting empty, the process
has limiting completion probability one. Its limiting expected
charge `c` satisfies

    c S ≤ 2^74 n² w^5.

`Support.Process` uses uniform ordered pairs while `S < 16m` or
`n < 512wm`. Before any step with `mS ≤ n` or `m ≤ 131072w²`, it
switches to the deterministic final construction. In the remaining
range each state retries joint trials from scratch, refreshing the
pool for every attempt. `Support.Process.tends` truncates each such
state at a common number of attempts `t` and proves both limits.
The exchanges inside each attempt use the exact accepted law whose
geometric truncations converge separately.

`Support.Moment.expand` gives the finite distribution represented by
the continuation operator. Its positive-mass outcomes are actual
successor matchings satisfying the gain and validity conditions.
`Support.Process.bound` uses a single harmonic potential to account
for the whole adaptive execution. `Support.Process.route` supplies
a successful route through positive-mass states, ending in an ordered
pair of witness permutations. The charge includes insertion work,
all exchange attempts and the walk allowances above. Computing the
acceptance predicate on the walk and the cost of restoring or copying
a matching remain outside the charge.

### Stopping at any number of remaining labels

`Partial.partial_abelian` allows any input and any target `1 ≤ R ≤ n`.
Fix a reference set of `S` indices, with maximum multiplicity at most
`F`, where `1 ≤ F ≤ S`. For `L ≥ 1` satisfying `n F ≤ R L S` and
the usual word bounds `w ≥ 16`, `n < 2^w`, the limiting completion
probability is one. The process ends with exactly `R` pending indices
and limiting expected charge `c` satisfying

    c S ≤ 2^73 n² L w^5.

`Partial.Window.cover` uses `Q = min(⌊n/m⌋, ⌊S/F⌋)`, yielding
`n ≤ 2 L m Q`. This trial applies directly when `16m ≤ S`,
`512wm ≤ n` and `131072w² ≤ m`. The process uses individual
insertions elsewhere. Each successful trial reduces the number of
holes by `g` with `m−R ≤ 2^63 w³ L g`. The harmonic credit is now
a function of `m−R`. `Partial.Route.result` verifies that every
positive-mass route ends in a valid matching of the required size.

### An unconditional expected charge at the fourth-root scale

`expected_abelian` and `expected_cyclic` apply to every zero-sum
input, any `L` with `n ≤ L⁴`, and `w ≥ 16`, `n < 2^w`. They
return permutations giving the requested sums, a process with
limiting success probability one, and a limiting expected charge

    c ≤ 2^75 n L w^6.

`Expected.split` uses values of multiplicity above `L²`. When they
cover half the input, at most `L` of them meet the frequent-value
criterion. Otherwise at least half the input is available for the
partial construction with `R = min(n,2L)` and `F = min(S,L²)`.
`Expected.light_finish` verifies completion on every such terminal
matching by single insertions and the zero-sum condition.
`Expected.Run.tends` and `Expected.Run.bound` prove the limits and
cost for either choice. This algorithm differs from the older
`Quarter` trace construction. Its charges include failed trials,
and the same scope limits on the selection and checking of
walks and the implementation of exchanges apply.

## Long walks in the extended construction

### Quadratic cuts and integral continuations

`Long.Chain.cut` uses the squared Euclidean norms at successive
smoothing stages in place of pointwise peak bounds. A chain of
`r` stages with `2 k ‖fᵢ‖² ≤ N H` for the step of radius `k` out
of each stage and `‖fᵣ‖² ≤ N P` satisfies, for every set and
every completion permutation,

    f₀(A) ≤ N/8 + 2(r+1) P |A| + 2 r (r+1) H |∂A|.

`Long.Chain.integral` proves existence of an integral flow from
any integer supply with at least `F+N/8` available, exit and gate
capacities given by the corresponding coefficients, and transition
capacity `F`. `Long.Chain.paths` extracts simple paths of at most
`4 C` visits avoiding any designated set `U`. At least
`3F/4 − |U| C` paths survive. For exit capacity `B` and gate
capacity `C`, the respective sums of squared terminal and visit
counts are bounded by `F B` and `F C²`. This is a mathematical
existence proof through integral circulation and minimization.

### Sampling the supply for flow

`Long.reflected` is the weighted second-moment estimate for a
common reflected start set with independent draws at each index.
`Long.first_visits` bounds squared counts of packet visits to
destinations, counting a packet at most once per destination before
erasing loops. `Long.scheme` fixes the dyadic smoothing kernels
before the random experiment. `Long.Scheme.tail` proves that all
quadratic tests hold jointly except with probability at most `1/8`.
`Long.Scheme.extend` transfers this to the actual surviving packets.

`Long.flow_continuations` combines all these steps. Write
`m = |U|`, `a` for the number of distinct first labels and
`Q = ⌈n/(mL)⌉`. The hypotheses include `w ≥ 1024`, `n < 2^w`,
`m ≤ A a`, `a ≤ n`, `131072 A w² ≤ L`, `2L ≤ m`, `m² L ≤ 4n`,
`16 w^10 ≤ d ≤ Q`, the prepared spectral bound on `U`, the
first-label spread condition with `(1+2|E|) d ≤ w n`, and the
generator conditions `|reach D| ≥ Q`, `2 |ball D w| ≥ d`.
For every fixed completion, over the reflection and all packets
of `16w+1` labels, with probability at least `1/2` the initial
visits and loads pass the stated bounds and at least `mQ/4`
short integral paths are available. Here `B = w^6` and
`C = ⌈Q/d⌉ w^10`. The returned paths carry the blocking-flow
certificate described below.

### Continuations along disjoint lists in a quotient

`Long.ListWalk.quotient_continuations` proves that at least
one quarter of reflected packet experiments retain at least
half the packets while simultaneously meeting bounds on the
two resource loads and the three quadratic energies. The inputs
include a quotient homomorphism, a constant first-label image,
a bound on the exceptional destinations, and distinct prefix sums
of each list's projected increments. The numerical assumptions
are in `Long.ListWalk.Trial`. Its error rate includes checking
all positions on the list, even beyond the sampled stopping time.
`Long.ListWalk.Cosets.separate_times` proves disjointness of the
possible destinations at different stopping times for each fixed
start and list. The argument for the terminal row uses this
disjointness before averaging over the independent list choice.
The theorem takes its spectral bounds, lists and quotient data
as hypotheses.

### Common packing estimates

`Long.keep_bound` removes all walks meeting a forbidden set.
If the original packet count is `N` and at least `N/4` paths
remain before this step, at least `N/8` remain afterwards
under `64 |T| vol ≤ N²`. Here `T` is the forbidden set and
`vol` is the sum of squared visit counts. `Long.clash_bound`
charges ordered pairs of intersecting paths to this same sum.

`Long.independent` proves that appending independent uniform
labels has probability at least `3/8` of meeting the simultaneous
requirements for distinct endpoints, pair score and label load.
The inputs include the pre-append energy, an overlap test and
a numerical exponential bound for the final load.
`Long.accounting` proves a further conditional success probability
of at least `3/8` over the reflection and greedy order for the
representative endpoints. `Long.board_order` gives the precise
guarantee on every scan with a good prefix. `Long.lower_gain`
and `Long.limit_size` give the numerical count after capping the
batch. The estimates use the explicit inequalities in `Long.Budget`
and the pair score budget. They hold for either kind of
continuation.

### Charged blocking flows

The trial uses a blocking-flow trace for the surviving packets.
`Blocking.attempt` constructs a capped run even on a network with
insufficient supply. `Blocking.partial_flow` and `Blocking.from_cut`
give the success guarantee from a reference flow and from a cut
inequality respectively. `Blocking.Done` certifies at most `20 C`
phases, at most `n (2|D|+5)` table slots, and a charge bounded by

    320 (n + F C) (|D|+2)².

The charge includes the local search, augmentation, extraction
and output terms defined in `Blocking.Charge`. The phase trace
records the blocking and distance properties used to charge a
phase. The implementation of the searches on an array machine
remains separate.

`Blocking.extend` applies the stronger stopping rule to the actual
supply in `Long.flow_trial`. It uses a comparison flow of value
`⌊3N/4⌋` to reach `⌈N/2⌉` units, where `N = mQ`. This changes
the constants from the half-target version of the argument.
After discarding paths with more than `4 C` visits and paths
meeting the vacant set, at least `N/4` remain.
`Long.Delivered.funded` bounds this charge and the
allowance of `N L` for the resulting slots when `|D| ≤ w`
and `C ≤ L`. The generator branch uses
`Operational.Routing` to record the flow run, extraction and
charges even when the favorable cut estimates fail.

### From candidates to successful matchings

`Long.Spin` combines a probability of success and a positive
unnormalized law on the successful outcomes. Rejections have
zero mass in the latter. `Reserve.Performed` fixes the admissible
trial laws to `Operational.short`, `Operational.flow` and
`Operational.lists`. Each runs on every supplied first pool.
The corresponding `_probability` theorems give at least `1/64`
success on a good first pool. This includes random preparation,
reflected starts, packet draws and the greedy scan. Both long
branches include a last independent draw from the pool of final
labels. The earlier trials `Long.flowRun`, `Long.listRun`
and `Long.shortRun` remain available for comparison.

The new trials skip spectral, energy and prefix-quality tests.
`Operational.Routing.reaches` validates the target flow value
for any legal blocking run under the cut estimates. Routing can
still supply paths when the target is missed. After filtering the
walks and picking representatives, the full scan checks conflicts
against retained candidates. The cap on batch size precedes
the two reflections. `Operational.closeOffers` tests the actual
increase in matching size. This permits successful outcomes
outside the sufficient events used in the probability estimates.

`Long.Window` lists the coarse numerical conditions. The theorems
`Long.Window.setup`, `flow_capacity` and `list_capacity` convert
them into the energy, overlap, packing and load budgets.
`Long.Generators` gives the reach, ball size and available copies
of every generator. `Long.ListRange` and `Long.QuotientData` give
the corresponding list counts, exception bounds, and injectivity
of offsets in the quotient. `Long.Supply` enforces availability
and disjointness. These steps allow an occurrence type larger than
the group, since the partial assignment may use temporary labels.

Every accepted output satisfies `Long.Outcome`. Its preparation
preserves the used indices and the hole count. If `m` is that
count and `g` is the gain, the subsequent `Long.Progress` proves

    0 < g ≤ ⌈m/L⌉,     m ≤ L Λ g.

It also gives the actual two-reflection execution, validity,
and at most `min(2g,⌈m/L⌉)` bills covering all new indices.
`Long.Routed.associate` matches source multiplicities to distinct
surviving packets. `Long.Routed.copies` supplies disjoint copies
for different selected slots. The list branch bills a whole list
even if only a prefix is used. The cost estimates
`Long.trialCharge_le` and `Long.longCharge_le` apply on every
attempt. They include the expected preparation cost, the first
packets, three full passes for final updates and an explicit
allowance for scanning and routing.

`Operational.flow_charge` bounds the actual blocking charge
and reflection work even for a rejected trial.
`Operational.local_scan` gives the same retained set using
only local tests on candidate pairs and at most `m²` comparisons.
`Operational.short_test` and `Operational.long_test` verify
the pair tests for the two types of resource conflict.
`Operational.local_allowance` combines the blocking budget
and a charge of `64L` per comparison within the long allowance.

## Reserves and terminal correction

`Reserve.quantile` chooses a frequency threshold. The library
constructs short generators and a bank of their occurrences,
or disjoint lists with injective prefix sums modulo a subgroup,
or a large set contained in a coset. See `Reserve.generators`,
`Reserve.prepare_generators` and `Reserve.prepare_lists`.
`Reserve.proper_coset` handles the subgroup calls abstractly,
with a user-specified solution relation. The total child order
is the parent order, and every child has at most half its order.
`Reserve.Size.kits` and `Reserve.Stage.window` connect these
sets to the numerical regime of the extended construction.

`Long.samplePool` chooses uniformly without replacement from
a distinct population `Z`. Its mass is one. For a sample `T`
of size `p` satisfying `16p ≤ |Z|` and any `d ≤ |Z|`,
`Long.sample_error` gives failure probability at most
`4n exp(−p/4096)` for the following single event. Every
`U ⊆ T` with `10|U| ≥ 9p` satisfies `Long.GoodPool x U d`.
Thus there is an exceptional set `E` with `d |E| ≤ 256n`
and all other Fourier coefficients of the uniform label law
are at most `2/3` in norm. `Long.sample_failure` bounds this
error by `1/16` when `32768 w ≤ p`, `w ≥ 16` and `n < 2^w`.
`Long.Robust.inl` transports the event to the combined type of
original and temporary indices.

`Reserve.Packed.deploy` supplies the actual trial laws at every
reachable stage of a capped run. `Reserve.Policy.Run` retries
on the old state following rejection. After acceptance it
continues with the specific successful-outcome law.
`Reserve.Performed.paid` and `Reserve.Open.update` ensure
that subsequent stages retain the stated reserves. Under
the good-sample event, `Reserve.schedule` gives at least
`1/2` probability of reaching the stopping range in
`L Λ²` trials. `Reserve.charged` derives a companion
`Reserve.Policy.Charged` with the same recursion and success
probability. Its mean charge is between zero and `k n Λ`
for any cap `k`, even on a poor initial sample.

`Template.correct` starts from a partial permutation with the
light mass and excess conditions of `Template.Problem` and
`Template.Within`. `Template.Within.start` gives the required
budget for a state with `L` to `2L` holes, all excess in a
set of at most `L/64` frequent values, and the per-value gap
bound. `Template.Trials.estimate` and `Template.Round.estimate`
control repeated sampling and the associated inspections.
`Template.BlockRun.success` gives probability at least `1/2`
per block. `Template.Correction.result` gives ordered witness
permutations. At the standard scales, `Template.standard_correct`
bounds the mean fee by `Λ⁵ n L`, including retries, setup,
trading and mixing paths, scans, installations, and the final
insertions. `Reserve.Substitution.correction` establishes the
connection from the temporary-label assignment to this problem.

`Reserve.Policy.Charged.terminal` and `Reserve.Policy.Terminal.law`
give the law of terminal states. `Reserve.Flight.check` composes
this law with template correction, giving limiting success probability
at least `1/2` for good initial samples. A positive limiting success
probability implies an ordered witness. The mean charge is at most
`L Λ² n Λ + Reserve.finalCap n L Λ`. `Reserve.Delivery.varies`
handles varying terminal tests on the early placement process.
`Reserve.Report.Limits.retry` handles simultaneous truncation of
the nested retry procedures. `Reserve.UsingKit.check` also averages
over the initial support sample and proves success at least `1/4`.
`Reserve.UsingKit.restart` concludes limiting success one with
expected charge at most four times the one-attempt bound for each
of the three nonrecursive branches.

## Choosing by multiplicities

`Adaptive.J` is the least `j` for which the top `j` counts
have sum at least `n/j`. `Adaptive.Top` handles ties by allowing
any subset whose smallest count is at least every omitted count.
`Adaptive.Top.maximal` and `Adaptive.least_iff` prove that this
criterion agrees with the existence of any qualifying set of
at most `j` values. With support size `S`, the estimates
`Adaptive.square_root` and `Adaptive.single` give

    J ≤ ⌈√S⌉,     J ≤ ⌈n/f⌉

for each positive frequency `f`. `Adaptive.select` chooses
between three processes using integer comparisons on `T`, `J`,
`S` and `n`. `Adaptive.frequent` and `Adaptive.dense` establish
the two input-sensitive alternatives including their witnesses
and limiting charges. Given a third process of limiting expected
charge at most `n T K` where `T⁵ ≤ 32n`, `Adaptive.adaptive`
gives limiting success one and expected charge at most

    2 n min(n^(1/5), J, n/S) max(K, 2^74 (w+2)^6).

`Adaptive.rounded_lo` and `Adaptive.rounded_hi` verify the
integer choice `T = ⌈n^(1/5)⌉`.

## Decision queries and rejection sampling

`Decision.Tree.consistent` couples executions that agree on all
inspected input indices. `Decision.deterministic` and
`Decision.Tree.optimal` give the deterministic query bound.
For group order greater than one, `Decision.expected_reads`
bounds the expected number of distinct indices read on the zero
input below by `(1−2ε)n`, given error at most `ε` on each input.
`Decision.third` specializes this to `n/3`.
`Decision.deterministic_tree` counts probes on an actual adaptive
decision tree. `Decision.tree_law` and `Decision.finite_tape`
allow an arbitrary distribution on a finite set of such trees
selected by a random seed.

`Words.one_index` and `Words.single_mean` give uniform sampling
from a bounded range by rejection of out-of-range words and
an expected draw count at most two. The range may adapt to the
earlier accepted words. `Words.eight` bounds by `2^(-n)` the
probability of exceeding `8n` draws for up to `2n` requests.
The source words are assumed uniform.

For a prescribed list of `n−1` distinct occurrence indices,
`FixedOrder.tree` and `FixedOrder.bounds` use the same insertion
rule and order for the mean and tail bounds on path lengths.
`FixedOrder.joint_mean` bounds expected raw draws plus successful
lookups by `2n√n + 4n` at any draw cutoff. `FixedOrder.joint_tail`
bounds the probability of exceeding either `8n` raw draws or
`5n√n` successful lookups by `exp(−√n) + 2^(−n)`. Both use
two bounded requests per ordered pair.

## Bounds for restricted insertion procedures

`Fixed.quadratic` gives a zero-sum cyclic input for every
`n ≥ 1`. Every execution of the specified fixed rule on that
input costs exactly `(n−1)(n−2)/2` successful lookups.

`Lower.avgShort_min` bounds the average shorter orientation.
`Lower.avgShort_refined` sharpens this bound for distinct values.
`Lower.best_scale` and `Lower.worst_exact` give two-sided
bounds on one plus the minimum length at prescribed order,
number of holes and available support. The exact-order lower
bound uses feasibility of these counts. `Lower.hard_scale`
gives explicit cyclic states when `2^27 m ≤ n`.
`Lower.near_half_one` and `Lower.near_half_distinct` give
families approaching half the group order. These results concern
a specified partial state and the insertion operation.

`Lower.ShortPlan.expected` gives at most `8 n^(4/3) f^(1/3)`
expected path length over the shorter-orientation process under
a multiplicity bound `f`. `Lower.race` justifies alternating
probes in both directions. `Lower.ProbePlan.expected`
bounds their expected total by twice the displayed bound plus
`3(m−1)/2`, starting from `m` holes. `Lower.ShortEnd.finish` certifies the
corresponding witness. `Lower.repair_upper` and
`Lower.repair_lower` concern arbitrary changes of assignment
with exactly two holes. For each cyclic order `n ≥ 4` there is
a state requiring at least `⌊(n−2)/2⌋` changed sources, even
if the repair may use any method. The upper bound on this
quantity holds for every finite abelian group of order `n`.

`Lower.Binary.Alternating.ordered` and `Lower.Binary.Alternating.any_order`
give finite upper and lower bounds on the cyclic binary example
with one balancing occurrence. The latter covers every order,
including one in which the balancing occurrence is inserted early.
`Lower.Binary.plan_shuffle` and `Lower.Binary.Alternating.shorter_every`
connect the random pending-index procedure with uniform shuffling.
`Lower.Binary.bounds.asymptotic` gives the two-sided `n log n`
bound above the explicit logarithmic threshold.

## Limits of verification

The library uses classical choice and finite sets. It establishes
mathematical witnesses, traces, and explicit charge inequalities.
It does not verify C++ code, word-RAM implementations, full storage bounds,
random-bit generation, sampling from individual bits, or the costs of finding
window orders, implementing table operations, and
performing integer or Fourier arithmetic. Interpreting the charges as
runtime bounds uses the implementation arguments in the paper.

The earlier `Quarter` construction gives existence of traces with
the stated counts. Its charges omit failed trials, searching for
cheap branches, generating the candidate samples and computing
the packings. They do not imply that all choices attain those
counts or that the selected traces can be found within the same
budget. For the extended construction, the individual trial charges
cover the mathematically specified work and explicit allowances.
The implementation costs of testing all conditions, maintaining
auxiliary tables and choosing witnesses are outside this model.
