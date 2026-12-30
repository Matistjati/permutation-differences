import ModularGame.Partial.Numerics

/-!
# Continuation costs in a dense stage and a single insertion
-/
open Finset
noncomputable section
namespace ModularGame.Partial
open Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  {M : Matching I G} {x : I → G} {m S w F L R : ℕ}
  {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}

theorem Contract.pay (s : Contract x m S w L R p b K) (spn : 0 < S)
    (active : R < m) {c : Matching I G → ℝ}
    (child : ∀ N, Progress x m w L R N →
      c N ≤ value (Fintype.card G) N.holes.card w L R / S) :
    (b+K c)/p ≤ value (Fintype.card G) m w L R / S := by
  let V := value (Fintype.card G) m w L R
  let D := 304*(Fintype.card G:ℝ)^2*w
  have sp : 0 < (S:ℝ) := Nat.cast_pos.mpr spn
  have le (N : Matching I G) (ok : Progress x m w L R N) :
      c N ≤ (V-D)/S := by
    apply (child N ok).trans
    apply div_le_div_of_nonneg_right _ sp.le
    exact le_sub_iff_add_le'.mpr (deduct active ok.less ok.floor ok.gain _)
  have tail := s.rule.mono le
  rw [s.rule.constant] at tail
  have fee : b/p ≤ D/S := (le_div_iff₀ sp).mpr s.price
  rw [add_div]
  have cont : K c / p ≤ (V-D)/S := by
    apply (div_le_div_of_nonneg_right tail s.positive.le).trans
    rw [mul_div_cancel_left₀ _ s.positive.ne']
  apply (add_le_add fee cont).trans
  rw [← add_div,add_sub_cancel]

theorem prefix_cost (ok : M.Valid x) (a : Setting (Fintype.card G) S w F L R)
    (active : R < M.holes.card) (early : Individual (Fintype.card G) M.holes.card S w)
    (two : 1 < M.holes.card) (i : I) {c : G×G → ℝ}
    (child : ∀ p ∈ M.holes.offDiag,
      c p ≤ value (Fintype.card G) (M.holes.card-1) w L R / S) :
    (∑ p ∈ M.holes.offDiag, ((M.toll x i p:ℝ) + c p))/M.holes.offDiag.card ≤
      value (Fintype.card G) M.holes.card w L R / S := by
  let V := value (Fintype.card G) (M.holes.card-1) w L R
  let n := Fintype.card G
  let m := M.holes.card
  have sp : 0 < (S:ℝ) := Nat.cast_pos.mpr a.sp
  have pos := Matching.pair_count_pos two
  have cap := sum_le_sum child
  rw [sum_const,nsmul_eq_mul] at cap
  have left : M.meanToll x i ≤ (n:ℝ)^2/(m*((m:ℝ)-1)) := by
    apply (Matching.mean_le_quotient ok i two).trans
    have mp : (1:ℝ) < m := by exact_mod_cast two
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ok.card_used_le) (Nat.cast_nonneg _)
  have right : (∑ p ∈ M.holes.offDiag,c p)/M.holes.offDiag.card ≤ V/S := by
    rw [div_le_iff₀ pos,mul_comm (V / _)]
    exact cap
  rw [sum_add_distrib,add_div]
  rcases early with h|h
  · apply (add_le_add left right).trans
    rw [le_div_iff₀ sp,add_mul,div_mul_cancel₀ _ sp.ne']
    exact one a h active
  have cheap := (Matching.mean_le_used x i two).trans (Nat.cast_le.mpr ok.card_used_le)
  apply (add_le_add cheap right).trans
  rw [le_div_iff₀ sp,add_mul,div_mul_cancel₀ _ sp.ne']
  exact small a h active

end ModularGame.Partial
