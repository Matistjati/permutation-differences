import ModularGame.Template.Cost
import ModularGame.Template.Standard

/-!
# An explicit logarithmic envelope for all charges
-/
namespace ModularGame.Template

variable {w Z Λ : ℕ}

theorem round_factor_le (wp : 1 ≤ w) (zp : 1 ≤ Z) :
    roundFactor w Z ≤ 128*w*Z := by
  have a : w ≤ w*Z := Nat.le_mul_of_pos_right _ zp
  have b : Z ≤ w*Z := Nat.le_mul_of_pos_left _ wp
  unfold roundFactor
  linarith only [wp,a,b]

theorem block_factor_le (wp : 1 ≤ w) (zp : 1 ≤ Z) :
    blockFactor w Z ≤ 2^37*w^5*Z := by
  have d : 0 < w^3 := pow_pos wp _
  have small : Z ≤ w^3*Z := Nat.le_mul_of_pos_left _ d
  have a : loss (8192*w^2) (8*Z) w + 2*Z + 1 ≤ 2^28*w^3*Z := by
    unfold loss
    linarith only [zp,small]
  exact (Nat.mul_le_mul_left (512*w^2) a).trans (le_of_eq (by ring))

theorem overhead_bound (wp : 1 ≤ w) (zp : 1 ≤ Z) :
    overhead w Z ≤ 2^50*w^6*Z^2 := by
  have z : w ≤ w^6*Z^2 := (Nat.le_self_pow (by decide : 6 ≠ 0) w).trans
    (Nat.le_mul_of_pos_right _ (pow_pos zp _))
  have a := Nat.mul_le_mul (block_factor_le wp zp) (round_factor_le wp zp)
  unfold overhead
  linarith only [wp,z,a]

theorem overhead_le (wp : 1024 ≤ w) (base : w^200 ≤ Λ) :
    overhead w (Λ^2*w^54) ≤ Λ^5 := by
  have hp : 1 ≤ w := by omega
  have lp : 0 < Λ := (pow_pos hp _).trans_le base
  have a : 2^50 ≤ w^5 := by
    exact (by decide : 2^50 ≤ (1024:ℕ)^5).trans (Nat.pow_le_pow_left wp _)
  have pay : 2^50*w^114 ≤ Λ := by
    calc
      _ ≤ w^5*w^114 := Nat.mul_le_mul_right _ a
      _ = w^119 := (pow_add w 5 114).symm
      _ ≤ w^200 := Nat.pow_le_pow_right hp (by decide)
      _ ≤ Λ := base
  apply (overhead_bound hp (show 0 < Λ^2*w^54 from Nat.mul_pos
    (pow_pos lp _) (pow_pos hp _))).trans
  calc
    _ = (2^50*w^114)*Λ^4 := by ring
    _ ≤ Λ*Λ^4 := Nat.mul_le_mul_right _ pay
    _ = Λ^5 := by ring

end ModularGame.Template
