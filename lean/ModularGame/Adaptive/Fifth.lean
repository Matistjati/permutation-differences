import ModularGame.Adaptive.Select

/-!
# Comparing the integer threshold with the fifth root
-/
open Finset Filter
noncomputable section
namespace ModularGame.Adaptive

def fifth (n : ℕ) := (n:ℝ)^(1/5:ℝ)
def rounded (n : ℕ) := ⌈fifth n⌉₊

theorem fifth_pow (n : ℕ) : (fifth n)^5 = n := by
  unfold fifth
  rw [← Real.rpow_mul_natCast (by positivity),show (1/5:ℝ)*↑(5:ℕ)=1 by norm_num,
    Real.rpow_one]

theorem rounded_lo (n : ℕ) : n ≤ (rounded n)^5 := by
  have p := pow_le_pow_left₀ (show 0 ≤ fifth n by unfold fifth; positivity)
    (Nat.le_ceil (fifth n)) 5
  rw [fifth_pow] at p
  exact_mod_cast p

theorem rounded_hi (n : ℕ) (np : 0 < n) : (rounded n)^5 ≤ 32*n := by
  have lo : 1 ≤ fifth n := Real.one_le_rpow (by exact_mod_cast np) (by norm_num)
  have last : (rounded n:ℝ) ≤ 2*fifth n := by
    unfold rounded
    linarith only [lo,Nat.ceil_lt_add_one (zero_le_one.trans lo)]
  have hi := pow_le_pow_left₀ (by positivity) last 5
  rw [mul_pow,fifth_pow,show (2:ℝ)^5=32 by norm_num] at hi
  exact_mod_cast hi

theorem fifth_upper {n T : ℕ} (hi : T^5 ≤ 32*n) : (T:ℝ) ≤ 2*fifth n := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by unfold fifth; positivity)
  rw [mul_pow,fifth_pow,show (2:ℝ)^5=32 by norm_num]
  exact_mod_cast hi

variable {I G : Type*} [Fintype I] [DecidableEq G] [Fintype G] [AddCommGroup G]
  {x : I → G} {w T : ℕ} {P : Algorithm I G} {K : ℝ}

def paperRate (x : I → G) :=
  min (fifth (Fintype.card G)) (min (J x:ℝ) ((Fintype.card G:ℝ)/Support.support x))

omit [AddCommGroup G] in
theorem rate_bound (x : I → G) (hi : T^5 ≤ 32*Fintype.card G) :
    rate x T ≤ 2*paperRate x := by
  unfold rate paperRate
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact min_le_min (fifth_upper hi) (le_mul_of_one_le_left (by positivity) (by norm_num))

variable [DecidableEq I]

theorem adaptive (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) (hi : T^5 ≤ 32*Fintype.card G)
    (base : Result x P (Fintype.card G*(T:ℝ)*K)) :
    Result x (select x w T P) (2*Fintype.card G*paperRate x*max K (overhead w)) := by
  apply (combined size zero big lo base).mono
  have nn : 0 ≤ max K (overhead w) := le_max_of_le_right (by unfold overhead; positivity)
  apply mul_le_mul_of_nonneg_right _ nn
  linarith only [mul_le_mul_of_nonneg_left (rate_bound x hi) (Nat.cast_nonneg (Fintype.card G))]

end ModularGame.Adaptive
