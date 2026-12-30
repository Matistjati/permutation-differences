import ModularGame.Scales

/-!
# Arithmetic for the fifth-root choice

The padding inequalities are intentionally coarse. They accommodate
rounding both the frequency cutoff and the template length upwards.
-/
namespace ModularGame.Template.ScaleFacts
open Few
variable {n T w Λ L M D Z : ℕ}

theorem large (wp : 1024 ≤ w) (base : w^200 ≤ Λ) : 1024 ≤ Λ := by
  exact wp.trans ((Nat.le_self_pow (by decide : 200 ≠ 0) w).trans base)

theorem basic (wp : 1024 ≤ w) (base : w^200 ≤ Λ)
    (room : Λ^100 ≤ T) (len : L=T*Λ^10) :
    1024 ≤ L ∧ w^2 ≤ L ∧ Λ^2*w^54 ≤ L := by
  have lp := large wp base
  have le : 1 ≤ Λ := by omega
  have high : Λ^100 ≤ L := room.trans (by
    rw [len]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have floor : Λ ≤ L := (Nat.le_self_pow (by decide : 100 ≠ 0) Λ).trans high
  refine ⟨lp.trans floor,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 2 ≤ 200)).trans
      (base.trans floor)
  have short : w^54 ≤ Λ :=
    (Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 54 ≤ 200)).trans base
  calc
    _ ≤ Λ^2*Λ := Nat.mul_le_mul_left _ short
    _ = Λ^3 := by ring
    _ ≤ Λ^100 := Nat.pow_le_pow_right le (by decide)
    _ ≤ _ := high

theorem fourth (hi : T^5 ≤ 32*n) (wp : 1024 ≤ w) (base : w^200 ≤ Λ)
    (room : Λ^100 ≤ T) (len : L=T*Λ^10) : 16*L^4 ≤ n := by
  have lp := large wp base
  have pow : 512 ≤ Λ^60 := by
    exact (by omega : 512 ≤ Λ).trans (Nat.le_self_pow (by decide) _)
  have pad : 512*Λ^40 ≤ T :=
    (Nat.mul_le_mul_right _ pow).trans (by rw [← pow_add]; exact room)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32)
  calc
    _ = T^4*(512*Λ^40) := by rw [len]; ring
    _ ≤ T^4*T := Nat.mul_le_mul_left _ pad
    _ = T^5 := by ring
    _ ≤ 32*n := hi

theorem template_small (lo : n ≤ T^5) (wp : 1024 ≤ w) (base : w^200 ≤ Λ)
    (room : Λ^100 ≤ T) (len : L=T*Λ^10) (approx : D*L^4 ≤ 2*n) :
    2*(D+1) ≤ L/4 := by
  have lp := large wp base
  have high := (basic wp base room len).1
  have pow : 128 ≤ Λ^50 := (by omega : 128 ≤ Λ).trans (Nat.le_self_pow (by decide) _)
  have le : 64*D ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < L) 4)
    calc
      _ = 64*(D*L^4) := by ring
      _ ≤ 64*(2*n) := Nat.mul_le_mul_left _ approx
      _ = 128*n := by ring
      _ ≤ Λ^50*T^5 := Nat.mul_le_mul pow lo
      _ = _ := by rw [len]; ring
  omega

theorem mixed (w2 : w^2 ≤ L) (wp : 1024 ≤ w) (room : 16*L^4 ≤ n) :
    (L/4)*((2+2*w)*L)^2 ≤ n := by
  calc
    _ ≤ L*(4*w*L)^2 := Nat.mul_le_mul (Nat.div_le_self _ _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
    _ = 16*L^3*w^2 := by ring
    _ ≤ 16*L^3*L := Nat.mul_le_mul_left _ w2
    _ = 16*L^4 := by ring
    _ ≤ n := room

theorem cutoff (lp : 0 < L) (cut : M=n ⌈/⌉ L^2) (low : n ≤ D*L^4) :
    M ≤ D*L^2 := by
  rw [cut,ceilDiv_le_iff_le_mul (pow_pos lp 2)]
  exact low.trans (le_of_eq (by ring))

theorem trading (lp : 1024 ≤ L) (dp : 0 < D) (w2 : w^2 ≤ L)
    (bound : M ≤ D*L^2) (slack : Z ≤ L) (approx : D*L^4 ≤ 2*n) :
    8*((2+2*w)*L+2*L*D*Z+(L+L/4+1)*M) ≤ n := by
  have high : w ≤ L := (Nat.le_self_pow (by decide : 2 ≠ 0) w).trans w2
  have low : 1 ≤ D := dp
  have enough : 1 ≤ L := by omega
  have a : (2+2*w)*L ≤ 4*D*L^3 := by
    calc
      _ ≤ 4*L*L := Nat.mul_le_mul_right _ (by omega)
      _ = 4*1*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ low)
        (Nat.pow_le_pow_right enough (by decide))
  have b : 2*L*D*Z ≤ 2*D*L^3 := by
    calc
      _ ≤ 2*L*D*L := Nat.mul_le_mul_left _ slack
      _ = 2*D*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right enough (by decide))
  have c : (L+L/4+1)*M ≤ 2*D*L^3 :=
    (Nat.mul_le_mul (by omega : L+L/4+1 ≤ 2*L) bound).trans (le_of_eq (by ring))
  have pay : 128*D*L^3 ≤ 2*n := by
    apply le_trans _ approx
    rw [show 128*D*L^3 = D*L^3*128 by ring,show D*L^4=D*L^3*L by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  linarith only [a,b,c,pay]

end ModularGame.Template.ScaleFacts
