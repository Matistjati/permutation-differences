import ModularGame.Rates

/-!
# Explicit exponential estimates in one trial

Take 16mw random flips. Each exponential term is bounded by
exp(−16w). The elementary envelopes below absorb the remaining
polynomial factors in the union bounds.
-/
noncomputable section
namespace ModularGame.Few
open Mixing

variable {n m d w : ℕ}

def decay (w : ℕ) := Real.exp (-16*(w:ℝ))

def envelope (w : ℕ) := Real.exp (w:ℝ)

def margin (m w : ℕ) := 24 * Real.sqrt ((m:ℝ)*w)

theorem log_envelope (big : n < 2^w) : (n:ℝ) ≤ envelope w := by
  calc
    _ ≤ (2:ℝ)^w := by exact_mod_cast big.le
    _ ≤ Real.exp 1 ^ w := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul,mul_one]; rfl

theorem one_envelope (w : ℕ) : 1 ≤ envelope w := by
  exact Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)

theorem tail_product (big : 16 ≤ w) :
    9 * envelope w ^ 3 * decay w ≤ 1/2 := by
  have eq : envelope w ^ 3 * decay w = Real.exp (-(13*(w:ℝ))) := by
    unfold envelope decay
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring_nf
  rw [mul_assoc,eq,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have w16 : (16:ℝ) ≤ w := by exact_mod_cast big
  linarith [Real.add_one_le_exp (13*(w:ℝ))]

theorem bias_decay (mp : 0 < m) (w : ℕ) : bias m (steps m w) = decay w * m := by
  have p : (0:ℝ) < m := by exact_mod_cast mp
  unfold bias steps decay
  push_cast
  congr 2
  field_simp

theorem bias_one (mp : 0 < m) (big : m < 2^w) :
    bias m (steps m w) ≤ 1 := by
  rw [bias_decay mp]
  apply (mul_le_mul_of_nonneg_left (log_envelope big) (show 0 ≤ decay w from
    (Real.exp_pos _).le)).trans
  unfold decay envelope
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith [Nat.cast_nonneg (α:=ℝ) w]

theorem margin_nn (m w : ℕ) : 0 ≤ margin m w := by unfold margin; positivity

theorem spectral_cap (mp : 0 < m) (wp : 0 < w) (big : m < 2^w) :
    (2 * (bias m (steps m w) + margin m w))^2 ≤ (spectral m w:ℝ) := by
  have one : 1 ≤ (m:ℝ)*w := by exact_mod_cast Nat.mul_pos mp wp
  have sq := Real.one_le_sqrt.mpr one
  have bound : 2 * (bias m (steps m w) + margin m w) ≤ 50 * Real.sqrt ((m:ℝ)*w) := by
    unfold margin
    linarith [bias_one mp big]
  have low : 0 ≤ 2 * (bias m (steps m w) + margin m w) := by
    unfold bias margin
    positivity
  apply (pow_le_pow_left₀ low bound 2).trans
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  unfold spectral
  push_cast
  linarith

theorem spectral_decay (mp : 0 < m) (w : ℕ) :
    Real.exp (-(margin m w ^ 2)/(18*m)) ≤ decay w := by
  have p : (0:ℝ) < m := by exact_mod_cast mp
  apply Real.exp_le_exp.mpr
  rw [margin,mul_pow,Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  linarith [show (0:ℝ) ≤ m*w by positivity]

theorem peak_decay (np : 0 < n) (size : m*d ≤ n) (w : ℕ) :
    Real.exp (-(peak w:ℝ) + steps m w * (2 * ((d:ℝ)/n))) ≤ decay w := by
  have p : (0:ℝ) < n := by exact_mod_cast np
  have e : (m:ℝ)*d ≤ n := by exact_mod_cast size
  apply Real.exp_le_exp.mpr
  unfold peak steps
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) w),
    show (0:ℝ) ≤ n*w by positivity]

theorem overlap_decay (np : 0 < n) (wp : 0 < w) (m d : ℕ) :
    Real.exp (-(overlap n m d w:ℝ)/terminal w +
      steps m w * steps m w * (4 * ((d:ℝ)/n)/terminal w)) ≤ decay w := by
  have p : (0:ℝ) < n := by exact_mod_cast np
  have wp' : (0:ℝ) < w := by exact_mod_cast wp
  let k := (d*m^2) ⌈/⌉ n
  have e : (d:ℝ)*m^2 ≤ k*n := by exact_mod_cast ceil_lower np (d*m^2)
  apply Real.exp_le_exp.mpr
  unfold overlap terminal steps
  push_cast
  field_simp
  unfold k at e
  linarith [show (0:ℝ) ≤ d*m^2 by positivity]

end ModularGame.Few
