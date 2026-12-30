# Paper-to-Lean index

> The full Lean library described here is in `anc/lean/` of the paper's Hexagon
> submission, not in this repository. Paths ending in `.lean` refer to that
> directory. Copy `COVERAGE.md` there before running `Audit.lean`.

The numbers follow the 6/5 manuscript. Names are relative to **ModularGame**.
Read [the proof guide](README.md) for precise costs and hypotheses.
A finite charge counts the resources in the proof trace. The algorithms
still rely on the paper for their implementation, word-operation and
storage bounds. An existence proof of a cheap path through a computation
does not by itself bound its expected charge.

For the other direction, a statement about a construction with a
particular bounded charge can be stronger than an existence assertion
about permutations. For instance `hall` alone would establish the
output part of every construction theorem. The table points to the
proofs that address each algorithm.

| No. | Paper label | Proofs and limits |
| --- | --- | --- |
| 1 | `thm:main` | `fast_abelian`, `fast_cyclic`, `Assembly.construct`, `fast_cost`. Complete deterministic witness trace with an explicit charge. |
| 2 | `thm:sharper` | `fifth_law`, `adaptive_law`, `fifth_cyclic_law` and `adaptive_cyclic_law` give output laws and limiting mean charge including restarts and recursion. `Cutoff.fifth` and `Cutoff.adaptive` include the inner exchange retries. `fifth_all` and `adaptive_all` apply to every scalar process. `Hierarchy.frequent_abelian` and `Support.dense_abelian` supply the two alternatives. |
| 3 | `lem:insertion` | `Matching.trace_exists`, `Matching.extend_valid`, and `Matching.Trace` identify the path followed by insertion, its exact length and its effect. |
| 4 | `lem:disjoint` | `Matching.path_extend_eq` and `Matching.batch_exec` preserve the other paths and bound the simultaneous charge. |
| 5 | `lem:flip` | `Matching.pairing_exists`, `Matching.Pairing.image` and `Matching.Pairing.change` allow any specified subset. |
| 6 | `thm:random` | `Matching.Plan.expected_two`, `Matching.Average.tail` and `random_tail` give the mean and tail for adaptive next indices, including fixed input order. `FixedOrder.tree` and `FixedOrder.bounds` implement a prescribed occurrence order. `FixedOrder.joint_mean` and `FixedOrder.joint_tail` charge raw rejection draws and traversed arcs in the same process. `Fixed.quadratic` checks the bad example for a prescribed hole rule. |
| 7 | `lem:sparse` | `Sparse.complete`, `Sparse.round_charge`, `Sparse.extract`. The proof includes recalculating the score and updating the state. |
| 8 | `lem:energy` | `Energy.prepare` handles both energies at once, with supporting increment identities `Energy.pure_insert` and `Energy.mixed_insert`. |
| 9 | `lem:dense` | `Dense.realize`, `Dense.part_query` and `Dense.finite_windows`. `Ranks.partition`, `Ranks.dense_windows`, `Ranks.span_reflect`, `Ranks.query` and `Ranks.local_table` give order and window properties and query counts. |
| 10 | `lem:blend` | `Blend.balanced`, `Blend.merge`, `Blend.Tree.cost` and `Blend.build`. `Blend.Pivot.merge` and `Blend.Build.bounded` record the integer tableau, pivots, bit bounds and dyadic levels. The charge assigns the fourth power of the dimension to the linear algebra at each merge. |
| 11 | `thm:limited-high` | `Hierarchy.frequent_abelian`, `Hierarchy.frequent_half` give convergence, expected charge and witnesses. The proof uses a degree-two decomposition at every level. |
| 12 | `lem:trade` | `Trade.exchange`, `Trade.uniform_limit` and `Trade.retry_mean` include rejected choices. |
| 13 | `lem:route` | `Matching.Routing.simultaneous` and `Matching.Routing.trail_work` implement the simultaneous changes for given compatible walks. |
| 14 | `lem:mixholes` | `MixingJoint.distribution` proves the joint sample and work law with the stated simultaneous probability. `Mixing.forecast`, `Mixing.dual_forecast`, `Mixing.increasing`, `Mixing.difference`, `Mixing.weighted` and `Endpoints.spectral_tail` establish finite concentration and charge estimates. |
| 15 | `lem:pack` | `Endpoints.pack_resources` bounds simultaneous conflicts with extra forbidden pairs. |
| 16 | `lem:two-reflections` | `Virtual.two_reflections`, `Virtual.open_half` and `Virtual.Chosen.realize` include opening, restoration and the gain. |
| 17 | `lem:virtual-pack` | `Marks.graph_bound`, `Marks.draws` and `Marks.pack` account for marks and additional conflicts. |
| 18 | `lem:virtual-short` | `Samples.Scale.short_walk` and `Samples.prepared_batch` prove the short-walk trial under finite parameter conditions. |
| 19 | `lem:partial-walk` | `Partial.partial_abelian`, `Partial.Process.bound` and `Partial.Route.result` include all attempts and work without a sum hypothesis. |
| 20 | `thm:dense-support` | `Support.dense_abelian` gives an expected charge with the support-size factor, including retries. `Operational.Early.nested_retry` also bounds simultaneous walk and exchange cutoffs at each active state. |
| 21 | `cor:quarter` | `expected_abelian`, `expected_cyclic` include all retries. The separate `quarter_abelian` only controls selected successful traces. |
| 22 | `cor:virtual-early` | `Reserve.early` and `Reserve.early_replaced` give a uniform expected bound for the retained light mass, including the version with temporary labels. |
| 23 | `lem:partialflow` | `Blocking.partial_flow`, `Blocking.from_cut`, `Blocking.attempt`, `Blocking.extend` and `Blocking.Streaming.finish_online` include finite work estimates for the search with and without a feasible flow. `Flow.Split.integral_tail`, `Long.Chain.integral` and `Long.paths` give integral flow and short path decompositions. |
| 24 | `lem:virtual-cont` | `Long.flow_continuations`, `Long.ListWalk.quotient_continuations`, `Long.accounting` and `Long.Series.Sound.chosen` give the two continuations and common packing. `Operational.flow_probability`, `Operational.lists_probability` and `Operational.short_probability` give the actual trial guarantees. See `Operational.Routing.reaches`, `Operational.flow_charge`, `Operational.local_scan` and `Operational.local_allowance` for the flow search and pairwise greedy tests. |
| 25 | `lem:template-correct` | `Template.Within.start`, `Template.Within.after`, `Template.correct`, `Template.Correction.account` and `Template.standard_correct` check the adaptive rounds, convergence, expected charge and final permutations. |
| 26 | `lem:proper-coset` | `Reserve.proper_coset` constructs padded zero-sum subproblems and permits any solver relation. Orders sum to the parent order, each is at most half, and final insertions cost at most twice the parent order. |
| 27 | `thm:moderate` | `Reserve.moderate` joins the branches. See `Reserve.quantile`, `Reserve.Size.prep`, `Reserve.UsingKit.restart`, `Reserve.Family.respond`, `Reserve.Family.Post.dominates` and `Reserve.failed_calls`. `Reserve.wider_charged` allows additional successes. `Reserve.by_depth` and `Reserve.at_root` account for all subgroup levels. |
| 28 | `prop:count` | `Counting.history_outputs` and `witness_count` give the exact history count, an upper bound per output and the cleared integer inequality. `Counting.output_probability` gives the probability bound for uniform histories. |
| 29 | `thm:linear-recourse` | `Lower.repair_upper` and `Lower.repair_lower` prove the bounds for repairing the specified state, even allowing arbitrary reassignment of the moved labels. |
| 30 | `prop:ordered-binary-short` | `Lower.Binary.ordered_upper`, `Lower.Binary.Alternating.ordered_tree` and `Lower.Binary.eventually_log` give the ordered bounds, including the total over all steps. |
| 31 | `lem:convolution` | `Convolution.exact_convolution` and `Convolution.cell_convolution` prove exact recovery with finite precision and packing estimates. `Convolution.ladder`, `Ranks.reflected_log`, `Ranks.tiling_log` and `Ranks.Plan.convolution` treat the group chain, ranks and cells. The fast integer multiplication bound is external. |
| 32 | `thm:elementary` | `elementary_abelian`, `deterministic_bound` and `Rounds.block` give the complete trace and charge. `Ranked.elementary`, `Ranked.Planned.generated` and `Ranked.Passes.generated_budget` include ranked prefix generation, reads and table updates for abelian groups. |
| 33 | `thm:shortest-path` | `Lower.best_is_min`, `Lower.best_mean` and `Lower.avgShort_refined` bound the shorter orientation via a second moment. `Lower.hard_scale_family`, `Lower.near_half_one` and `Lower.near_half_distinct` give matching families. |
| 34 | `cor:short` | `Lower.shortPlan_exists`, `Lower.ShortPlan.expected` and `Lower.ShortEnd.finish` give the expected number of arcs and certify the output. `Lower.ShortPlan.probes` and `Lower.ProbePlan.expected` also account for alternating predecessor lookups. |
| 35 | `prop:short-example` | `Lower.Binary.Alternating.any_order`, `Lower.Binary.plan_shuffle`, `Lower.Binary.Alternating.shorter_every` and `Lower.Binary.eventually_log` treat the example with the balancing label in any position. |
| 36 | `thm:exact-path` | `Lower.best_scale`, `Lower.hard_scale` and `Lower.worst_exact` establish the bounds with prescribed group order, holes and support size. `Lower.feasible` and `Lower.feasible_empty` treat feasibility. |

## Other claims and variants

* `hall`, `Decision.Tree.optimal`, `Decision.Tree.consistent`,
  `Decision.deterministic`, `Decision.inspected`,
  `Decision.expected_reads`, `Decision.third`,
  `Decision.deterministic_tree` and `Decision.finite_tape` cover feasibility,
  the optimal deterministic query bound and the lower bound for
  bounded-error decision on an explicit list.
* `Words.one_index`, `Words.single_mean`, `Words.timeout` and
  `Words.eight` analyse the bounded integer sampler. The model
  assumes independent uniform draws from a word-sized range. It
  does not formalise a source of random bits.
* `Counting.equiprobable`, `Counting.mass_one`, `Counting.zero_count`,
  `Counting.total_witnesses`, `Counting.mean_count`,
  `Counting.mean_ratio`, `Counting.mean_ratio_limit` and
  `Counting.triples` treat the counting applications. The permanent
  statements are `Counting.permanent_identity`, `Counting.support_iff`
  and `Counting.coefficient_lower`. Comparisons to prior asymptotics
  use the cited literature.
* `Adaptive.J`, `Adaptive.least_iff`, `Adaptive.square_root` and
  `Adaptive.single` give the multiplicity threshold and its bounds.
  `Adaptive.Result` describes the output and two limiting estimates.
  The formal charge at the fifth-root scale uses an explicit logarithmic
  power of 5201, with a fourth-root construction for small sizes.
* `fifth_abelian`, `adaptive_abelian`, `fifth_cyclic` and `adaptive_cyclic`
  supply the scalar reports. See [the output laws](OUTPUTS.md) for the
  relation between `Outputs.Successful` and those reports. In particular
  `Outputs.Node.check` and `Outputs.ReturnsLaw.check` certify support and
  expected charges, including postprocessing that depends on the tuple
  of child answers.
* `Tableau.pivot_det`, `Tableau.pivot_row`, `Tableau.pivot_entry`
  and `Tableau.pivot_quot` cover the integer identities and exact
  division. `Blend.Pivot.State.bits`, `Blend.Pivot.State.codes`,
  `Blend.Pivot.Code.cross` and `Blend.Pivot.Code.update` bound
  the stored coordinates and intermediate arithmetic.
  `Blend.Pivot.balanced` and `Blend.Tree.precision` carry these
  bounds to the interval and colour trees. The proof controls
  aggregate shortage. Integer operation times remain external.
* `Cutoff.fifth` and `Cutoff.adaptive` give capped processes for
  every admitted law. They share the limiting expected charge and
  output distribution of the corresponding conditional process.
  `Cutoff.uniform_support`, `Cutoff.adaptive_support` and
  `Cutoff.Shared.finite` relate positive probability under the cap
  to legal executions and to positive mass in the limiting law.
  `Outputs.every_fifth` and `Outputs.every_adaptive` cover all
  conditional laws, with `Outputs.fifth_envelope` and
  `Outputs.selected_envelope` for the finite charge comparisons.
* `Chairs.criterion`, `Chairs.cyclic` and `Chairs.multiplicity` give
  the chair formulation, including repetitions. `Chairs.deterministic`
  transfers the deterministic bound. `Cutoff.ordered` and
  `Cutoff.chairgame` include the adaptive scan and output charges
  for the capped construction. `InputScan.table_eq`, `InputScan.top`
  and `InputScan.correct` certify the histogram, descending prefixes
  and threshold scan, with at most $64n$ abstract operations.
* `Operational.Marked.early` and `Operational.Marked.price` justify
  the marking pass used for early matching and dense support.
  `Operational.flow_and_scan`, `Operational.short_width`,
  `Operational.lists_width` and `Operational.routed_width` concern
  the size and cost of comparisons in the long phase.
  `Operational.Early.partial_capped`, `Operational.Early.dense_capped`
  and `Reserve.Corrects.synchronize` include exchange samplers in
  the common cutoff. `TemplateCut.Coupled.same_limit` compares the
  distributions of correction outputs.
* `WeightedDepth.root` weights local budgets by depth plus one
  in each admitted subgroup tree. `WeightedDepth.fifth_budget`
  gives the resulting uniform inequality. `WeightedDepth.chain`
  bounds the sum of orders on a halving path.
* The frequent-value proof uses a degree-two decomposition. The long
  walk proofs use modified rounding, restore the matching on rejection
  and account for the computational steps with finite allowances. The
  convolution proof uses entrywise error bounds. The binary lower
  bound uses an amortised argument. See the formalisation section
  for details.

The additional results in the longer lower-bound supplement are
outside this index.
