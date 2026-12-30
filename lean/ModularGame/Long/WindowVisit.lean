import ModularGame.Long.WindowRoom
import ModularGame.Long.FlowRecords

/-!
# The first-visit and flow energy envelopes
-/
noncomputable section
namespace ModularGame.Long.Window
open Samples Scale

variable {n m a z d w L Λ : ℕ}

theorem area {Q : ℕ} (size : m*Q ≤ n) (np : 0 < n) :
    (Q:ℝ)^2*((m:ℝ)^2/n) ≤ m*(Q:ℝ) := by
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr np)]
  have le : m*(Q:ℝ) ≤ n := by exact_mod_cast size
  linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ m*(Q:ℝ) by positivity)]

variable (u : Window n m a z d w L Λ)
include u

theorem precede :
    8*visitBound m n a (Scale.quota n m L) (time w) (Few.spectral m w) ≤
      (m*(Scale.quota n m L:ℝ))*w^7*((Scale.quota n m L:ℝ)/a+(length n m d L:ℝ)^2) := by
  let Q := Scale.quota n m L
  let R := length n m d L
  let J := (time w:ℝ)+1
  have b := u.setting.range
  have high : J ≤ 17*(w:ℝ) := by unfold J; exact_mod_cast b.steps
  have jp : 0 ≤ J := by unfold J; positivity
  have one : (1:ℝ) ≤ w := by exact_mod_cast u.wp
  have rp : (1:ℝ) ≤ R := by exact_mod_cast u.rp
  have sq := pow_le_pow_left₀ jp high 2
  have left : 8*(J^2+J) ≤ (w:ℝ)^7 := by
    have ub : 4096*(w:ℝ)^2 ≤ (w:ℝ)^7 := by
      exact_mod_cast (power u.lo (k:=2) (t:=2) (c:=4096) (by decide)).trans
        (Nat.pow_le_pow_right u.wp (show 2+2 ≤ 7 by decide))
    linarith only [high,sq,ub,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg w),
      sq_nonneg (w:ℝ)]
  have right : 8*4096*(w:ℝ)*J^2 ≤ (w:ℝ)^7 := by
    have ub : 10000000*(w:ℝ)^3 ≤ (w:ℝ)^7 := by
      exact_mod_cast (power u.lo (k:=3) (t:=3) (c:=10000000) (by decide)).trans
        (Nat.pow_le_pow_right u.wp (show 3+3 ≤ 7 by decide))
    linarith only [ub,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg w),
      show 0 ≤ (w:ℝ)^3 by positivity]
  have area' := area b.cap b.np
  have term : (Q:ℝ)^2*(4096*m*w*(J^2/a)) = m*(Q:ℝ)*(8*4096*w*J^2)*(Q/(a:ℝ))/8 := by ring
  change 8*visitBound m n a Q (time w) (Few.spectral m w) ≤ m*(Q:ℝ)*w^7*(Q/(a:ℝ)+(R:ℝ)^2)
  unfold visitBound Few.spectral
  push_cast
  change 8*((Q:ℝ)^2*((m:ℝ)^2/n*J^2+4096*m*w*(J^2/a))+m*Q*J) ≤ _
  linarith only [term,
    mul_le_mul_of_nonneg_right area' (sq_nonneg J),
    mul_le_mul_of_nonneg_left left (show 0 ≤ m*(Q:ℝ) by positivity),
    mul_le_mul_of_nonneg_left right (show 0 ≤ m*(Q:ℝ)*(Q/(a:ℝ)) by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) rp 2)
      (show 0 ≤ m*(Q:ℝ)*w^7 by positivity)]

theorem combined {Y : ℝ} (late : Y ≤ m*(Scale.quota n m L:ℝ)*(length n m d L:ℝ)^2*w^20) :
    2*(8*visitBound m n a (Scale.quota n m L) (time w) (Few.spectral m w)+Y) ≤
      maxVolume m a (Scale.quota n m L) (length n m d L) w := by
  let Q := Scale.quota n m L
  let R := length n m d L
  have coeff : 2*((w:ℝ)^7+w^20) ≤ (w:ℝ)^22 := by
    have low : (w:ℝ)^7 ≤ (w:ℝ)^20 := by
      exact_mod_cast Nat.pow_le_pow_right u.wp (show 7 ≤ 20 by decide)
    have high : 4*(w:ℝ)^20 ≤ (w:ℝ)^22 := by
      exact_mod_cast (power u.lo (k:=1) (t:=20) (c:=4) (by decide)).trans
        (Nat.pow_le_pow_right u.wp (show 1+20 ≤ 22 by decide))
    linarith only [low,high]
  unfold maxVolume
  linarith only [late,u.precede,
    mul_le_mul_of_nonneg_left coeff (show 0 ≤ m*(Q:ℝ)*(Q/(a:ℝ)+(R:ℝ)^2) by positivity),
    show 0 ≤ m*(Q:ℝ)*(Q/(a:ℝ))*w^20 by positivity]

theorem flow_capacity :
    Routed.Capacity (params n m z d w L) m n a z (Scale.quota n m L) (time w)
      (w^6) (length n m d L*w^10) (Few.spectral m w) := by
  apply u.room le_rfl
  · apply u.combined
    push_cast
    exact le_of_eq (by ring)
  push_cast
  have le : 8*(w:ℝ)^6 ≤ (w:ℝ)^8 := by
    exact_mod_cast (power u.lo (k:=1) (t:=6) (c:=8) (by decide)).trans
      (Nat.pow_le_pow_right u.wp (show 1+6 ≤ 8 by decide))
  linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ m*(Scale.quota n m L:ℝ) by positivity)]

end ModularGame.Long.Window
