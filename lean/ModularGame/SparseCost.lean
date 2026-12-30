import ModularGame.SparseRound
import Mathlib.Data.Nat.Log

/-!
# Charges for rounds and stages of sparse completion

The group order n and the integer scale L satisfy L³ ≤ n < (L+1)³.
Units of cost refer to the polynomial factors before logarithms in
convolution, search, and table maintenance.
-/
open Finset
noncomputable section
namespace ModularGame

structure CubeScale (n L : ℕ) : Prop where
  pos : 0 < L
  low : L^3 ≤ n
  high : n < (L+1)^3

variable {n L m b g q c : ℕ}

theorem CubeScale.upper (size : CubeScale n L) : n ≤ 8*L^3 := by
  have := size.pos
  exact size.high.le.trans ((Nat.pow_le_pow_left (by omega : L+1 ≤ 2*L) 3).trans
    (le_of_eq (by ring)))

theorem CubeScale.small (size : CubeScale n L) : L^2 ≤ n :=
  (Nat.pow_le_pow_right size.pos (by decide : 2 ≤ 3)).trans size.low

theorem CubeScale.fourth (size : CubeScale n L) : L^4 ≤ n*L := by
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ size.low

/-- Ceiling division at positive m. -/
def quota (m L : ℕ) := (m-1)/L + 1

theorem quota_range (pm : 0 < m) (pl : 0 < L) :
    m ≤ quota m L * L ∧ quota m L * L < m + L := by
  have := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((m-1)/L)) pl
  have := Nat.div_mul_le_self (m-1) L
  unfold quota
  rw [Nat.succ_mul] at *
  omega

namespace Sparse

/-- Scans, all updates, and work measured on the path traces. -/
def roundCharge (n m g q c : ℕ) := n + m^2 + (g+q)*n + q*m^2 + c

theorem round_charge (size : CubeScale n L) (lo : L ≤ m) (hi : m ≤ L^2)
    (hb : b = quota m L) (groups : g*b < m/2+b)
    (batches : q*m^2 ≤ 2949120*n*b) (paths : c ≤ (g+q)*n) :
    roundCharge n m g q c ≤ 110000000*n*L := by
  have pl := size.pos
  have pm : 0 < m := by omega
  have pb : 0 < b := by rw [hb]; exact Nat.succ_pos _
  obtain ⟨mb, bm⟩ := quota_range pm pl
  rw [← hb] at mb bm
  have count : g ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_left _ pb
    rw [mul_comm b g, mul_left_comm b 2 L]
    rw [mul_comm b L] at mb ⊢
    have : b ≤ L*b := Nat.le_mul_of_pos_left _ pl
    omega
  have bl : b ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_left _ pl
    rw [mul_comm L b, mul_left_comm L 2 L, ← sq]
    omega
  have ql : q ≤ 47185920 * L := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos pm : 0 < m^2) pl)
    calc
      _ = q*m^2 * L := by ring
      _ ≤ 2949120*n*b*L := Nat.mul_le_mul_right _ batches
      _ = 2949120*n*(b*L) := by ring
      _ ≤ 2949120*(8*L^3)*(2*m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ size.upper) (by omega)
      _ = 47185920 * L^2 * m * L := by ring
      _ ≤ 47185920 * L^2 * m * m :=
        Nat.mul_le_mul_left _ lo
      _ = _ := by ring
  have gs : (g+q)*n ≤ 47185922*(n*L) := by
    calc
      _ ≤ (47185922*L)*n := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have qs : q*m^2 ≤ 5898240*(n*L) :=
    batches.trans ((Nat.mul_le_mul_left _ bl).trans (le_of_eq (by ring)))
  have ms : m^2 ≤ n*L := (Nat.pow_le_pow_left hi 2).trans (by
    rw [← pow_mul]
    exact size.fourth)
  have nn : n ≤ n*L := Nat.le_mul_of_pos_right _ pl
  rw [roundCharge, mul_assoc 110000000]
  omega

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {X : Finset I} {x : I → G}

omit [AddCommGroup G] in
theorem scale_of_quota (size : CubeScale (Fintype.card G) L) (lo : L ≤ m) (hi : m ≤ L^2)
    (pos : 0 < X.card) (xm : X.card ≤ m) (cap : ∀ z, freq X x z ≤ quota m L) :
    Energy.Scale m (quota m L) X x := by
  have pl := size.pos
  have pm := lt_of_lt_of_le pl lo
  have mb := (quota_range pm pl).1
  refine ⟨pos, xm, Nat.succ_pos _, ?_, cap⟩
  calc
    _ = m*m := sq _
    _ ≤ L^2*(quota m L * L) := Nat.mul_le_mul hi mb
    _ = L^3 * quota m L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ size.low

end Sparse

/-- A rank for recursions removing at least a 1/r fraction per step.
The two terms are the dyadic range and the location within the range. -/
def rank (r m : ℕ) := 2*r*Nat.log 2 m + (r*m) / (2^Nat.log 2 m)

theorem rank_bound {r : ℕ} (hr : 0 < r) (le : m ≤ n) :
    rank r m ≤ 2*r*(Nat.log 2 n + 1) := by
  by_cases zero : m = 0
  · subst m
    simp [rank]
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have aux : r*m / (2^Nat.log 2 m) < 2*r := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact (Nat.mul_lt_mul_of_pos_left lt hr).trans_eq (by rw [pow_succ]; ring)
  have := Nat.mul_le_mul_left (2*r) (Nat.log_mono_right (b := 2) le)
  rw [rank, Nat.mul_add, mul_one]
  omega

theorem rank_decrease {r k : ℕ} (hr : 0 < r) (pm : 0 < m) (le : k ≤ m)
    (drop : m ≤ r*(m-k)) : rank r k < rank r m := by
  have b := Nat.log_mono_right (b := 2) le
  by_cases e : Nat.log 2 k = Nat.log 2 m
  · rw [rank, rank, e]
    apply Nat.add_lt_add_left
    have d := Nat.pow_log_le_self 2 pm.ne'
    have h : r*k + 2^Nat.log 2 m ≤ r*m := by
      have := Nat.mul_le_mul_left r le
      rw [Nat.mul_sub] at drop
      omega
    have div : (r*k + 2^Nat.log 2 m) / (2^Nat.log 2 m) ≤ r*m / (2^Nat.log 2 m) :=
      Nat.div_le_div_right h
    rw [Nat.add_div_right _ (by positivity)] at div
    exact div
  · have a := rank_bound hr (le_refl k)
    have h : 2*r*(Nat.log 2 k + 1) ≤ 2*r*Nat.log 2 m := Nat.mul_le_mul_left _ (by omega)
    have sec : 0 < r*m / (2^Nat.log 2 m) :=
      Nat.div_pos ((Nat.pow_log_le_self 2 pm.ne').trans (Nat.le_mul_of_pos_left _ hr))
        (by positivity)
    change rank r k < 2*r*Nat.log 2 m + r*m / (2^Nat.log 2 m)
    omega

end ModularGame
