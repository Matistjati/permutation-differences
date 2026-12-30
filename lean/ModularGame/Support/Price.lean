import ModularGame.Support.Numerics

/-!
# Continuation costs in a dense stage and a single insertion
-/
open Finset
noncomputable section
namespace ModularGame.Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {w : ℕ}
  {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}

omit [DecidableEq I] in
theorem support_pos (size : Fintype.card I = Fintype.card G) (x : I → G) :
    0 < (support x:ℝ) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  exact Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image _))

omit [AddCommGroup G] [DecidableEq I] in
theorem support_bound (x : I → G) : support x ≤ Fintype.card G :=
  card_le_univ _

omit [DecidableEq I] in
theorem Contract.pay (s : Contract x M w p b K) (size : Fintype.card I = Fintype.card G)
    (mp : 0 < M.holes.card) {c : Matching I G → ℝ}
    (child : ∀ N, Progress x M.holes.card w N →
      c N ≤ value (Fintype.card G) N.holes.card w / support x) :
    (b+K c)/p ≤ value (Fintype.card G) M.holes.card w / support x := by
  let V := value (Fintype.card G) M.holes.card w
  let R := 304*(Fintype.card G:ℝ)^2*w
  have sp := support_pos size x
  have le (N : Matching I G) (ok : Progress x M.holes.card w N) :
      c N ≤ (V-R)/support x := by
    apply (child N ok).trans
    apply div_le_div_of_nonneg_right _ sp.le
    exact le_sub_iff_add_le'.mpr (deduct mp ok.less ok.gain _)
  have tail := s.rule.mono le
  rw [s.rule.constant] at tail
  have fee : b/p ≤ R/support x := (le_div_iff₀ sp).mpr s.price
  rw [add_div]
  have cont : K c / p ≤ (V-R)/support x := by
    apply (div_le_div_of_nonneg_right tail s.positive.le).trans
    rw [mul_div_cancel_left₀ _ s.positive.ne']
  apply (add_le_add fee cont).trans
  rw [← add_div,add_sub_cancel]

omit [DecidableEq I] in
theorem prefix_cost (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (wp : 0 < w) (early : Early (Fintype.card G) M.holes.card (support x) w)
    (two : 1 < M.holes.card) (i : I) {c : G×G → ℝ}
    (child : ∀ p ∈ M.holes.offDiag,
      c p ≤ value (Fintype.card G) (M.holes.card-1) w / support x) :
    (∑ p ∈ M.holes.offDiag, ((M.toll x i p:ℝ) + c p))/M.holes.offDiag.card ≤
      value (Fintype.card G) M.holes.card w / support x := by
  let V := value (Fintype.card G) (M.holes.card-1) w
  let n := Fintype.card G
  let m := M.holes.card
  have sp := support_pos size x
  have pos := Matching.pair_count_pos two
  have cap := sum_le_sum child
  rw [sum_const,nsmul_eq_mul] at cap
  have left : M.meanToll x i ≤ (n:ℝ)^2/(m*((m:ℝ)-1)) := by
    apply (Matching.mean_le_quotient ok i two).trans
    have mp : (1:ℝ) < m := by exact_mod_cast two
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ok.card_used_le) (Nat.cast_nonneg _)
  have right : (∑ p ∈ M.holes.offDiag,c p)/M.holes.offDiag.card ≤ V/support x := by
    rw [div_le_iff₀ pos,mul_comm (V / _)]
    exact cap
  rw [sum_add_distrib,add_div]
  apply (add_le_add left right).trans
  rw [le_div_iff₀ sp,add_mul,div_mul_cancel₀ _ sp.ne']
  exact early.one wp (support_bound x) two

end ModularGame.Support
