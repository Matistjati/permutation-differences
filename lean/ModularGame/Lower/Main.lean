import ModularGame.Lower.NearHalf
import ModularGame.Lower.Feasible
import ModularGame.Lower.Distinct
import ModularGame.Lower.Parallel
import ModularGame.Lower.Repair
import ModularGame.Lower.Conclusions

/-!
# Reflection costs and arbitrary two-hole repairs

* Lower.avgShort_min and Lower.ShortPlan.expected give the shorter-path
  upper bounds for one step and a whole tree. Lower.avgShort_refined
  sharpens the second-moment term via the omitted diagonal.
  Lower.race and Lower.ProbePlan.expected count the lookups on both sides.
* Lower.best_scale and Lower.worst_exact give the two-sided scale at
  prescribed cyclic sizes. Lower.near_half_one and
  Lower.near_half_distinct give the densely packed examples.
  Lower.feasible and Lower.feasible_empty handle feasibility.
* Lower.repair_upper and Lower.repair_lower count old labels that must
  move, even with no restrictions on how to repair the state.
* Lower.Binary.ordered_upper covers arbitrary binary prefixes.
  Lower.Binary.Alternating.ordered_tree, any_order and shorter give
  explicit two-sided estimates. Lower.Binary.eventually_log puts
  those estimates in multiplicative form.
-/
