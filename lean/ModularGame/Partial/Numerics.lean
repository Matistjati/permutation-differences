import ModularGame.Partial.Stage

/-!
# Harmonic credit on excess vacancies

Only the difference m−R pays for future operations. A trial is charged
once for the whole interval through the first successful attempt.
-/
open Finset
noncomputable section
namespace ModularGame.Partial
open Support

def value (n m w L R : ℕ) := (n:ℝ)^2 * Few.credit (rate w*L) (m-R)

def budget (n w L : ℕ) := 2^73 * n^2 * L * w^5

variable {n m v S w F L R : ℕ}

theorem Setting.setup (a : Setting n S w F L R) :
    value n n w L R ≤ (budget n w L:ℝ) := by
  have h := Few.credit_bound a.wp ((Nat.sub_le n R).trans a.big.le) (rate w*L)
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))).trans
  unfold budget rate
  push_cast
  exact le_of_eq (by ring)

theorem one (a : Setting n S w F L R) (early : Early n m S w) (active : R < m) :
    (n:ℝ)^2/(m*((m:ℝ)-1))*S + value n (m-1) w L R ≤ value n m w L R := by
  have two : 1 < m := by have := a.rp; omega
  have high : S ≤ 512*w*m := by
    rcases early with h|h
    · exact h.le.trans (Nat.mul_le_mul_right _ (by have := a.wp; omega))
    exact a.pop.trans h.le
  have le : 2*S ≤ rate w*m := by
    linarith only [high,Nat.mul_le_mul_right m (rate_big a.wp)]
  have half : S ≤ rate w*(m-1) := by
    linarith only [le,Nat.mul_le_mul_left (rate w) (by omega : m ≤ 2*(m-1))]
  have frac : (n:ℝ)^2/(m*((m:ℝ)-1))*S ≤ (n:ℝ)^2*((rate w:ℝ)/m) := by
    have mp : (1:ℝ) < m := by exact_mod_cast two
    have pos : 0 < (m:ℝ)-1 := by linarith
    have rhs : (S:ℝ) ≤ rate w*((m:ℝ)-1) := by
      have h := (Nat.cast_le (α:=ℝ)).mpr half
      rwa [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at h
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left rhs (show 0 ≤ (n:ℝ)^2*m by positivity)]
  have pay : (rate w:ℝ)/m ≤ (↑(rate w*L:ℕ):ℝ)/(↑(m-R:ℕ):ℝ) := by
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ a.lp))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt active)) (Nat.cast_le.mpr (Nat.sub_le _ _))
  have step := Hierarchy.fractional (rate w*L) (show m-1-R ≤ m-R by omega)
  rw [show m-R-(m-1-R) = 1 by omega,Nat.cast_one,mul_one] at step
  unfold value
  linarith only [frac,mul_le_mul_of_nonneg_left pay (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left step (sq_nonneg (n:ℝ))]

theorem small (a : Setting n S w F L R) (last : m < fixed w) (active : R < m) :
    (n:ℝ)*S + value n (m-1) w L R ≤ value n m w L R := by
  have large : fixed w ≤ rate w := by
    unfold fixed rate
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right a.wp (by decide))
  have paid : 1*(m-R) ≤ rate w*L*1 := by
    rw [one_mul,mul_one]
    exact (Nat.sub_le m R).trans ((last.le.trans large).trans (Nat.le_mul_of_pos_right _ a.lp))
  have step := Few.pay (Nat.sub_pos_of_lt active) (by omega : m-1-R+1 = m-R) paid
  rw [Nat.cast_one] at step
  unfold value
  have high : (S:ℝ) ≤ n := Nat.cast_le.mpr a.pop
  linarith only [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left step (sq_nonneg (n:ℝ))]

theorem deduct (active : R < m) (small : v < m) (floor : R ≤ v)
    (gain : m-R ≤ factor w * L * (m-v)) (n : ℕ) :
    304*(n:ℝ)^2*w + value n v w L R ≤ value n m w L R := by
  have paid : 304*w*(m-R) ≤ rate w*L*(m-v) := by
    unfold factor at gain
    unfold rate
    linarith only [Nat.mul_le_mul_left (304*w) gain,Nat.zero_le (w^4*L*(m-v))]
  have step := Few.pay (Nat.sub_pos_of_lt active) (by omega : v-R+(m-v) = m-R) paid
  push_cast at step
  unfold value
  linarith only [mul_le_mul_of_nonneg_left step (sq_nonneg (n:ℝ))]

end ModularGame.Partial
