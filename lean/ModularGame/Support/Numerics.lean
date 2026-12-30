import ModularGame.Support.Stage
import ModularGame.Hierarchy.Potential

/-!
# One credit for all three regimes

Scale charges by the support size. Pay for a single uniform
insertion in the initial interval and for a complete trial with
retries in the middle interval using the same harmonic credit.
The additive term pays for the deterministic final interval.
-/
open Finset
noncomputable section
namespace ModularGame.Support

def rate (w : ℕ) := 2^72 * w^4

def fixed (w : ℕ) := 131072 * w^2

def value (n m w : ℕ) := (n:ℝ)^2 * (Few.credit (rate w) m + fixed w)

def budget (n w : ℕ) := 2^74 * n^2 * w^5

def Last (n m S w : ℕ) := m ≤ fixed w ∨ m*S ≤ n

def Early (n m S w : ℕ) := S < 16*m ∨ n < 512*w*m

variable {n m v S w : ℕ}

theorem fixed_big (wp : 0 < w) : 1 ≤ fixed w := by change 0 < 131072 * w^2; positivity

theorem rate_big (wp : 0 < w) : 1024*w ≤ rate w := by
  have high : w ≤ w^4 := by
    rw [show (4:ℕ) = 3+1 by decide,pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  exact Nat.mul_le_mul (by decide : 1024 ≤ 2^72) high

theorem setup (wp : 0 < w) (big : n < 2^w) :
    value n n w ≤ (budget n w:ℝ) := by
  have h := Few.credit_bound wp big.le (rate w)
  have pay : 2*rate w*w + fixed w ≤ 2^74*w^5 := by
    have low : w^2 ≤ w^5 := Nat.pow_le_pow_right wp (by decide)
    unfold rate fixed
    linarith only [low,Nat.zero_le (w^5)]
  have cast : 2*(rate w:ℝ)*w + fixed w ≤ 2^74*(w:ℝ)^5 := by exact_mod_cast pay
  unfold value budget
  push_cast
  apply (mul_le_mul_of_nonneg_left ((add_le_add h (le_refl (fixed w:ℝ))).trans cast)
    (sq_nonneg (n:ℝ))).trans
  exact le_of_eq (by ring)

theorem Last.cost (last : Last n m S w) (wp : 0 < w) (sn : S ≤ n) :
    (↑(m*n:ℕ):ℝ)*S ≤ value n m w := by
  have low : m*S ≤ n*fixed w := by
    rcases last with tail|tail
    · rw [mul_comm n]
      exact Nat.mul_le_mul tail sn
    exact tail.trans (Nat.le_mul_of_pos_right _ (fixed_big wp))
  have le : m*n*S ≤ n^2*fixed w := by linarith only [Nat.mul_le_mul_left n low]
  unfold value
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Few.credit_nonneg _ _)) (sq_nonneg (n:ℝ)))
  exact_mod_cast le

theorem Early.one (early : Early n m S w) (wp : 0 < w) (sn : S ≤ n)
    (two : 1 < m) :
    (n:ℝ)^2/(m*((m:ℝ)-1))*S + value n (m-1) w ≤ value n m w := by
  have high : S ≤ 512*w*m := by
    rcases early with h|h
    · exact h.le.trans (Nat.mul_le_mul_right _ (by omega))
    exact sn.trans h.le
  have le : 2*S ≤ rate w*m := by
    linarith only [high,Nat.mul_le_mul_right m (rate_big wp)]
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
  have step := Hierarchy.fractional (rate w) (Nat.sub_le m 1)
  rw [show m-(m-1) = 1 by omega,Nat.cast_one,mul_one] at step
  unfold value
  linarith only [frac,mul_le_mul_of_nonneg_left step (sq_nonneg (n:ℝ))]

theorem deduct (pos : 0 < m) (small : v < m) (gain : m ≤ factor w * (m-v)) (n : ℕ) :
    304*(n:ℝ)^2*w + value n v w ≤ value n m w := by
  have paid : 304*w*m ≤ rate w*(m-v) := by
    unfold factor at gain
    unfold rate
    linarith only [Nat.mul_le_mul_left (304*w) gain,Nat.zero_le (w^4*(m-v))]
  have step := Few.pay pos (Nat.add_sub_of_le small.le) paid
  push_cast at step
  unfold value
  linarith only [mul_le_mul_of_nonneg_left step (sq_nonneg (n:ℝ))]

end ModularGame.Support
