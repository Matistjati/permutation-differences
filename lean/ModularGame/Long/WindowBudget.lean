import ModularGame.Long.Window

/-!
# Resource, mark and gain bounds throughout the long range
-/
open Finset
noncomputable section
namespace ModularGame.Long.Window
open Samples Scale

variable {n m a z d w L Λ : ℕ} (u : Window n m a z d w L Λ)

theorem power (lo : 1024 ≤ w) {k t c : ℕ} (h : c ≤ 1024^k) :
    c*w^t ≤ w^(k+t) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (h.trans (Nat.pow_le_pow_left lo _))

include u

theorem marks : 4*(32*length n m d L*w^10) ≤ L := by
  have aux := (power u.lo (k:=1) (t:=10) (c:=128) (by decide)).trans
    (Nat.pow_le_pow_right u.wp (show 1+10 ≤ 40 by decide))
  linarith only [Nat.mul_le_mul_left (length n m d L) aux,u.short]

theorem budget : Budget n m (m*Scale.quota n m L) (Few.spectral m w)
    (32*length n m d L*w^10) (w^8) (time w+4) (Scale.load 1 w (Scale.quota n m L))
    (w^40) L := by
  have q := u.setting.range
  have wp := u.wp
  refine ⟨Nat.mul_pos q.mp q.qp,by positivity,q.mp,u.setting.cover,
    u.marks.trans (by have := u.large; omega),?_,?_,?_⟩
  · have aux : 50*w ≤ w^40 := by
      exact (by simpa using power u.lo (k:=1) (t:=1) (c:=50) (by decide) :
        50*w ≤ w^(1+1)).trans (Nat.pow_le_pow_right wp (by decide))
    apply q.mass.trans
    exact Nat.mul_le_mul_right _ aux
  · have aux : 4096*w ≤ w^40 := by
      exact (by simpa using power u.lo (k:=2) (t:=1) (c:=4096) (by decide) :
        4096*w ≤ w^(2+1)).trans (Nat.pow_le_pow_right wp (by decide))
    unfold Few.spectral
    linarith only [Nat.mul_le_mul_right m aux]
  have upper := Few.ceil_upper n (m*L)
  have size := u.setting.total
  have b := Nat.mul_le_mul_left (m*Scale.quota n m L) u.marks
  unfold Scale.quota at b ⊢
  linarith only [upper,size,b,Nat.le_mul_of_pos_left n (show 0 < w^40 by positivity),
    Nat.zero_le (m*(n ⌈/⌉ (m*L))*(32*length n m d L*w^10))]

theorem price : (params n m z d w L).price ≤ L*Λ := by
  have wp := u.wp
  have base : 1 ≤ w^8 := Nat.one_le_pow _ _ wp
  have le : w ≤ w^8 := Nat.le_self_pow (by decide : 8 ≠ 0) w
  have a : 32*(w^8+1)+2*(time w+4)+12 ≤ 128*w^8 := by unfold time; omega
  have r : radius (w^8) (time w+4) (w^40) ≤ w^49 := by
    unfold radius
    apply (Nat.mul_le_mul_right (w^40) a).trans
    rw [mul_assoc,← pow_add]
    exact power u.lo (k:=1) (t:=48) (c:=128) (by decide)
  have c : 1+8*radius (w^8) (time w+4) (w^40) ≤ 9*w^49 := by
    have := Nat.one_le_pow 49 w wp
    omega
  have b : 32*(w^8+1)*512 ≤ 32768*w^8 := by omega
  have num : 2*factor (w^8) (time w+4) (w^40) ≤ Λ := by
    have high := (power u.lo (k:=2) (t:=57) (c:=589824) (by decide)).trans
      ((Nat.pow_le_pow_right wp (show 2+57 ≤ 100 by decide)).trans u.slack)
    unfold factor
    linarith only [high,Nat.mul_le_mul b c]
  simp only [Params.price,params]
  linarith only [Nat.mul_le_mul_left L num]

end ModularGame.Long.Window
