import ModularGame.Long.Weight
import ModularGame.Long.Room

/-!
# Shared packing losses for the two branches
-/
noncomputable section
namespace ModularGame.Long
open Samples Scale

def maxVolume (m a Q R w : ℕ) : ℝ :=
  (m*(Q:ℝ)) * w^22 * (Q/(a:ℝ)+(R:ℝ)^2)

namespace Window
variable {n m a z d w L Λ : ℕ} (u : Window n m a z d w L Λ)
include u

theorem weighted :
    4*(maxVolume m a (Scale.quota n m L) (length n m d L) w*Few.overlap n m z w) ≤
      z*((w:ℝ)^40*((m*(Scale.quota n m L:ℝ))*m)) := by
  let Q := Scale.quota n m L
  let R := length n m d L
  let K := Few.overlap n m z w
  have pair : (L:ℝ)^2*K ≤ 12288*(w:ℝ)^2*(m*z) := by exact_mod_cast u.overlap_weight
  have high : (Q:ℝ)/a+(R:ℝ)^2 ≤ 2*(L:ℝ)^2 := u.visits_high
  have coeff : 98304*(w:ℝ)^24 ≤ (w:ℝ)^40 := by
    exact_mod_cast (power u.lo (k:=2) (t:=24) (c:=98304) (by decide)).trans
      (Nat.pow_le_pow_right u.wp (show 2+24 ≤ 40 by decide))
  change 4*(maxVolume m a Q R w*K) ≤ z*((w:ℝ)^40*((m*(Q:ℝ))*m))
  unfold maxVolume
  linarith only [
    mul_le_mul_of_nonneg_left high (show 0 ≤ (m:ℝ)*Q*w^22*K by positivity),
    mul_le_mul_of_nonneg_left pair (show 0 ≤ (m:ℝ)*Q*w^22 by positivity),
    mul_le_mul_of_nonneg_left coeff (show 0 ≤ (m:ℝ)*Q*m*z by positivity)]

theorem volume_room :
    64*(m*maxVolume m a (Scale.quota n m L) (length n m d L) w) ≤
      ((m:ℝ)*Scale.quota n m L)^2 := by
  unfold maxVolume
  linarith only [mul_le_mul_of_nonneg_left u.visits_low
    (show 0 ≤ (m:ℝ)^2 * Scale.quota n m L by positivity)]

theorem room {S : ℕ} {V E : ℝ} (width : S ≤ 4*(length n m d L*w^10))
    (cap : V ≤ maxVolume m a (Scale.quota n m L) (length n m d L) w)
    (terminal : 8*E ≤ (w:ℝ)^8*(m*(Scale.quota n m L:ℝ))) :
    Room (params n m z d w L) m z (Scale.quota n m L) (time w) S V E := by
  have wp := u.wp
  have rp := u.rp
  have low : w ≤ length n m d L*w^10 :=
    (Nat.le_self_pow (by decide : 10 ≠ 0) w).trans (Nat.le_mul_of_pos_left _ rp)
  refine ⟨rfl,?_,le_rfl,?_,?_,?_⟩
  · simp only [params,time]
    linarith only [width,low,wp]
  · simp only [params,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))
      (by norm_num)).trans u.volume_room
  · simp only [params,Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
      (by norm_num)).trans u.weighted
  simpa only [params,Nat.cast_mul,Nat.cast_pow] using terminal

end Window
end ModularGame.Long
