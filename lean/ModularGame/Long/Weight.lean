import ModularGame.Long.WindowBudget

/-!
# Rescaling the volume estimate

The terms Q/a and R² enter both the pruning test and the
summed pair weight. Here R is the length of a list.
-/
noncomputable section
namespace ModularGame.Long.Window
open Samples Scale

variable {n m a z d w L Λ : ℕ} (u : Window n m a z d w L Λ)
include u

theorem long_square : 128*w^22*(length n m d L)^2 ≤ Scale.quota n m L := by
  let R := length n m d L
  have high : 32768*w^22 ≤ w^80 := (power u.lo (k:=2) (t:=22) (c:=32768) (by decide)).trans
    (Nat.pow_le_pow_right u.wp (by decide))
  have small : (R*w^40)^2 ≤ L^2 := Nat.pow_le_pow_left u.short 2
  have aux := (small.trans u.seed).trans (Nat.mul_le_mul_left 256 u.above)
  change 128*w^22*R^2 ≤ _
  linarith only [Nat.mul_le_mul_right (R^2) high,aux]

theorem first_square : 128*w^22 ≤ a := by
  have high : 128*w^22 ≤ w^80 := (power u.lo (k:=1) (t:=22) (c:=128) (by decide)).trans
    (Nat.pow_le_pow_right u.wp (by decide))
  exact high.trans (u.wide.trans (by have := u.large; have := u.first; omega))

theorem overlap_weight :
    L^2*Few.overlap n m z w ≤ 12288*w^2*(m*z) := by
  have np := u.setting.range.np
  have lm : L ≤ m := by have := u.large; omega
  have small : L^2 ≤ m*z := by rw [sq]; exact Nat.mul_le_mul lm (lm.trans u.last)
  have large : n*(L^2*(1+(z*m^2) ⌈/⌉ n)) ≤ n*(3*(m*z)) := by
    have le := Few.ceil_upper (z*m^2) n
    linarith only [Nat.mul_le_mul_left (L^2) le,Nat.mul_le_mul_left n small,
      Nat.mul_le_mul_left (z*m) u.side]
  have tested := Nat.le_of_mul_le_mul_left large np
  unfold Few.overlap
  linarith only [Nat.mul_le_mul_left (4096*w^2) tested]

theorem visits_low :
    64*(w:ℝ)^22*((Scale.quota n m L:ℝ)/a+(length n m d L:ℝ)^2) ≤ Scale.quota n m L := by
  have ap : 0 < (a:ℝ) := Nat.cast_pos.mpr u.setting.range.nonempty
  have one : 128*(w:ℝ)^22*((Scale.quota n m L:ℝ)/a) ≤ Scale.quota n m L := by
    rw [← mul_div_assoc,div_le_iff₀ ap,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast u.first_square) (Nat.cast_nonneg _)
  have two : 128*(w:ℝ)^22*(length n m d L:ℝ)^2 ≤ Scale.quota n m L := by
    exact_mod_cast u.long_square
  linarith only [one,two]

theorem visits_high :
    (Scale.quota n m L:ℝ)/a+(length n m d L:ℝ)^2 ≤ 2*(L:ℝ)^2 := by
  have ap : 0 < (a:ℝ) := Nat.cast_pos.mpr u.setting.range.nonempty
  have one : (Scale.quota n m L:ℝ)/a ≤ (L:ℝ)^2 := by
    rw [div_le_iff₀ ap]
    have low : L ≤ a := by have := u.large; have := u.first; omega
    exact_mod_cast (u.below.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ low))
  have two : (length n m d L:ℝ)^2 ≤ (L:ℝ)^2 := by
    have := u.wp
    have le : length n m d L ≤ L := (Nat.le_mul_of_pos_right _ (show 0 < w^40 by positivity)).trans u.short
    exact_mod_cast Nat.pow_le_pow_left le 2
  linarith only [one,two]

end ModularGame.Long.Window
