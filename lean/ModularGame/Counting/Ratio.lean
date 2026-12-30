import ModularGame.Counting.Mean
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Comparing the mean and the uniform lower bound
-/
open Finset Filter
noncomputable section
namespace ModularGame.Counting

theorem mean_ratio {n : ℕ} (two : 1 < n) :
    mean n / lower n = (n:ℝ)*(1-1/(n:ℝ))^(n-1) := by
  have large : (1:ℝ) < n := by exact_mod_cast two
  have p : 0 < (n:ℝ) := zero_lt_one.trans large
  have q : 0 < (n:ℝ)-1 := sub_pos.mpr large
  have f : 0 < ((n-1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have diff : 1-1/(n:ℝ) = ((n:ℝ)-1)/n := by field_simp
  unfold mean lower
  rw [diff,div_pow,← Nat.mul_factorial_pred (show n ≠ 0 by omega),Nat.cast_mul]
  field_simp

theorem mean_ratio_limit :
    Tendsto (fun n : ℕ => mean n / lower n / n) atTop (nhds ((Real.exp 1)⁻¹)) := by
  have lim := ((Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_sub_atTop_nat 1)).inv₀
    (Real.exp_pos _).ne'
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 2] with n two
  have large : (1:ℝ) < n := by exact_mod_cast (show 1 < n from two)
  have p : 0 < (n:ℝ) := zero_lt_one.trans large
  have q : 0 < (n:ℝ)-1 := sub_pos.mpr large
  have eq : (1+1/((n:ℝ)-1))⁻¹ = 1-1/(n:ℝ) := by
    have d : 1+1/((n:ℝ)-1) = n/((n:ℝ)-1) := by field_simp; ring
    rw [d,inv_div]
    field_simp
  simp only [Function.comp_apply]
  rw [mean_ratio two,← inv_pow,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,eq]
  field_simp

end ModularGame.Counting
