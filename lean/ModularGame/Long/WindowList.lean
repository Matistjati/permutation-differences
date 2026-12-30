import ModularGame.Long.WindowVisit
import ModularGame.Long.ListAction

/-!
# Energy envelopes for the quotient branch
-/
noncomputable section
namespace ModularGame.Long.Window
open Samples Scale ListWalk

variable {n m a z d w L Λ : ℕ}

theorem end_cap {Q R : ℕ} {K : ℝ} (hi : 1024 ≤ w)
    (size : m*Q ≤ n) (np : 0 < n) (small : Q*K ≤ R*(w:ℝ)) :
    8*(8*endBound m n Q R (Few.spectral m w) K) ≤ (w:ℝ)^8*(m*(Q:ℝ)) := by
  have wp : 0 < w := by omega
  have high : 300000*(w:ℝ)^2 ≤ (w:ℝ)^8 := by
    exact_mod_cast (power hi (k:=2) (t:=2) (c:=300000) (by decide)).trans
      (Nat.pow_le_pow_right wp (show 2+2 ≤ 8 by decide))
  have one : (1:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 w wp
  have bound : 64*(2+4096*(w:ℝ)^2) ≤ (w:ℝ)^8 := by linarith only [one,high]
  have low : Q*(K/(R+1:ℝ)) ≤ w := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [small,Nat.cast_nonneg (α:=ℝ) w]
  unfold endBound Few.spectral
  push_cast
  linarith only [area size np,
    mul_le_mul_of_nonneg_left low (show 0 ≤ (Q:ℝ)*m*w by positivity),
    mul_le_mul_of_nonneg_left bound (show 0 ≤ m*(Q:ℝ) by positivity)]

theorem late_cap {Q R : ℕ} {K : ℝ} (hi : 1024 ≤ w) (rp : 0 < R)
    (size : m*Q ≤ n) (np : 0 < n) (small : Q*K ≤ R*(w:ℝ)) :
    8*lateBound m n Q R (Few.spectral m w) K ≤ m*(Q:ℝ)*(R:ℝ)^2*w^20 := by
  have wp : 0 < w := by omega
  have high : 100000*(w:ℝ)^2 ≤ (w:ℝ)^20 := by
    exact_mod_cast (power hi (k:=2) (t:=2) (c:=100000) (by decide)).trans
      (Nat.pow_le_pow_right wp (show 2+2 ≤ 20 by decide))
  have one : (1:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 w wp
  have bound : 8*(6+8192*(w:ℝ)^2) ≤ (w:ℝ)^20 := by linarith only [one,high]
  have hh : (1:ℝ) ≤ R := by exact_mod_cast rp
  have h : (R:ℝ)+1 ≤ 2*R := by linarith only [hh]
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  have hs : (R:ℝ)+1 ≤ 2*(R:ℝ)^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg R)]
  have mid := mul_le_mul small h (by linarith only [hh] :
    0 ≤ (R:ℝ)+1) (by positivity)
  unfold lateBound Few.spectral
  push_cast
  linarith only [
    mul_le_mul_of_nonneg_right (area size np) (sq_nonneg ((R:ℝ)+1)),
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ m*(Q:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ m*(Q:ℝ) by positivity),
    mul_le_mul_of_nonneg_left mid (show 0 ≤ (m:ℝ)*Q*w by positivity),
    mul_le_mul_of_nonneg_left bound (show 0 ≤ m*(Q:ℝ)*(R:ℝ)^2 by positivity)]

variable (u : Window n m a z d w L Λ)
include u

theorem list_capacity :
    ListWalk.Capacity (params n m z d w L) m n a z (Scale.quota n m L) (time w)
      (length n m d L) (Few.spectral m w) ((w:ℝ)/d) := by
  let Q := Scale.quota n m L
  let R := length n m d L
  have b := u.setting.range
  have wp := u.wp
  have rp : 0 < R := u.rp
  have width : R+1 ≤ 4*(R*w^10) := by
    have := Nat.le_mul_of_pos_right R (show 0 < w^10 by positivity)
    omega
  have small : Q*((w:ℝ)/d) ≤ R*(w:ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr u.dp)]
    have le : (Q:ℝ) ≤ R*(d:ℝ) := by exact_mod_cast Few.ceil_lower u.dp Q
    linarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg w)]
  exact u.room width
    (u.combined (late_cap u.lo rp b.cap b.np small))
    (end_cap u.lo b.cap b.np small)

end ModularGame.Long.Window
