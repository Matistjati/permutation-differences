import ModularGame.Lower.Examples

/-!
# Consequences for actual execution trees

The ordered rule is realized by Plan, while the shorter rule samples
pending occurrences as well as ordered pairs. The logarithmic estimates
are uniform in the size once the absolute threshold is reached.
-/
open Finset ModularGame.Matching
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary

theorem ordered_plan {I G : Type*} [DecidableEq I] [Fintype I] [AddCommGroup G]
    [DecidableEq G] [Fintype G] {M : Matching I G} {x : I → G} {L : List I}
    (size : Fintype.card I = Fintype.card G) (ok : M.Valid x) (q : Fixed M L) :
    Plan x M (eval false x L M) := by
  induction L generalizing M with
  | nil =>
    rw [eval]
    exact .leaf (by rw [ok.pending_holes size,q.count]; rfl)
  | cons i L ih =>
    rw [eval,expect_eq_sum_div_card]
    refine .node q.two (mem_pending.mpr (q.fresh i (.head _)))
      (c:=fun p => eval false x L (M.draw x i p)) ?_
    intro p hp
    obtain ⟨ok',run'⟩ := q.step (cheap:=false) ok hp
    exact ih ok' run'

theorem eventually_log :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, bounds n t →
      c*n*Real.log n ≤ t ∧ t ≤ 5*(n:ℝ)*Real.log n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (32800/rate))
  refine ⟨rate/4,div_pos rate_pos (by norm_num),N,?_⟩
  intro n hn t h
  have pos : 0 < (n:ℝ) := (Real.exp_pos _).trans (hN.trans_le (by exact_mod_cast hn))
  apply h.asymptotic
  exact (Real.le_log_iff_exp_le pos).mpr (hN.le.trans (by exact_mod_cast hn))

namespace Alternating

theorem ordered_tree {m : ℕ} (hm : 1 ≤ m) :
    let x := input m
    let M := empty (Fin (m+1)) (ZMod (m+1))
    (∑ i, x i) = 0 ∧ Plan x M (eval false x (order m) M) ∧
      bounds (m+1) (eval false x (order m) M) := by
  have card : Fintype.card (Fin (m+1)) = Fintype.card (ZMod (m+1)) := by
    rw [Fintype.card_fin,ZMod.card]
  exact ⟨zero m,ordered_plan card (empty_valid _) (Fixed.initial _
    (by rw [ZMod.card,(initial_order m).1]) (initial_order m).2),ordered hm false⟩

theorem shorter_every {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (tree : ShortPlan (input m) (empty _ _) c) : bounds (m+1) c :=
  shuffled_bounds (model m) (Fintype.card_fin _) (many m) (by omega) tree

end Alternating
end ModularGame.Lower.Binary
