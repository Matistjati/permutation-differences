import ModularGame.Applications.Decision

/-!
# Query lower bounds for adaptive decision trees

A random seed picks a deterministic tree. The choice of each subsequent
query in that tree may depend on all preceding answers. We transfer the
record lower bound to these trees with any finite law on the seed.
-/

open Finset Filter
namespace ModularGame.Decision
open Support Samples

variable {I G Ω : Type*} [DecidableEq I] [Fintype I] [AddCommGroup G]
  [Fintype G] [Fintype Ω]

/-- Every exact deterministic tree makes at least n queries on the zero
list, even when it is allowed to query a position repeatedly. -/
theorem deterministic_tree (size : Fintype.card I = Fintype.card G) (big : 1 < Fintype.card G)
    (Q : Tree I G)
    (correct : ∀ x : I → G, Tree.run x Q = true ↔ ∃ b c : I ≃ G, ∀ i, x i = b i + c i) :
    Fintype.card G ≤ (Tree.probes 0 Q).length := by
  rw [← size, ← card_univ]
  have eq : (Tree.probes 0 Q).toFinset = univ := deterministic size big Q.consistent correct
  rw [← eq]
  exact List.toFinset_card_le (Tree.probes 0 Q)

omit [Fintype I] [AddCommGroup G] [Fintype G] in
/-- The seed law induces a probability law on consistent records.
The same seed selects a tree for all possible inputs. -/
theorem tree_law (Q : Ω → Tree I G) (p : Ω → ℝ)
    (nn : ∀ a, 0 ≤ p a) (one : ∑ a, p a = 1) :
    Moment Consistent 1 (fun u => ∑ a, p a * u (Q a).record) := by
  constructor
  · intro c
    rw [← sum_mul, one]
  · intro u v le
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le _ (Q a).consistent) (nn a)
  · intro u v
    simp_rw [mul_add, sum_add_distrib]
  · intro c u
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro u v lim
    exact tendsto_finsetSum _ fun a _ =>
      tendsto_const_nhds.mul (lim _ (Q a).consistent)

/-- For every real weighting of a finite family of trees with error at
most ε on each input, the expected number of distinct positions read on
the zero list is at least n(1−2ε). -/
theorem finite_tape (size : Fintype.card I = Fintype.card G) (big : 1 < Fintype.card G)
    (Q : Ω → Tree I G) (p : Ω → ℝ) (nn : ∀ a, 0 ≤ p a) (one : ∑ a, p a = 1)
    (ε : ℝ)
    (risk : ∀ x : I → G, (∑ a, p a * flag
      (¬(Tree.run x (Q a) = true ↔ ∃ b c : I ≃ G, ∀ i, x i = b i + c i))) ≤ ε) :
    (Fintype.card G : ℝ) * (1 - 2*ε) ≤
      ∑ a, p a * ((Tree.probes 0 (Q a)).toFinset.card : ℝ) :=
  expected_reads size big (tree_law Q p nn one) risk

end ModularGame.Decision
