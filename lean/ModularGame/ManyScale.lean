import ModularGame.TwoStep
import ModularGame.Errors

/-!
# Integer scales for a two-exchange trial

The sampled endpoint count uses Q = ⌈n/(64mL)⌉. This constant
permits pools of size ⌊m/4⌋ even near the last stage m = L+1.
-/
namespace ModularGame.Many

variable {n L m k u w Q j p q : ℕ}

def quota (n m L : ℕ) := n ⌈/⌉ (64*m*L)
def rows (m : ℕ) := m/64
def partners (m : ℕ) := m/4
def rate (w : ℕ) := 2^18*w
def budget (w : ℕ) := 2^16*w
def factor (w : ℕ) := 2^70*w^2

structure Phase (n L m w : ℕ) : Prop where
  large : 128 ≤ L
  active : L < m
  order : m ≤ n
  power : n ≤ L^4
  bits : 16 ≤ w

namespace Phase

theorem lp (a : Phase n L m w) : 0 < L := by have := a.large; omega
theorem mp (a : Phase n L m w) : 0 < m := a.lp.trans a.active
theorem np (a : Phase n L m w) : 0 < n := a.mp.trans_le a.order
theorem wp (a : Phase n L m w) : 0 < w := by have := a.bits; omega
theorem kp (a : Phase n L m w) : 0 < rows m := by
  have := a.large
  have := a.active
  unfold rows
  omega
theorem up (a : Phase n L m w) : 0 < partners m := by have := a.kp; unfold partners rows at *; omega
theorem qp (a : Phase n L m w) : 0 < quota n m L := by
  have := a.lp
  have := a.mp
  exact Few.ceil_pos (by positivity) a.np

theorem qm (a : Phase n L m w) : quota n m L * m ≤ 2*n := by
  have le : quota n m L * m ≤ n ⌈/⌉ m * m := by
    apply Nat.mul_le_mul_right
    rw [quota,ceilDiv_le_iff_le_mul (by have := a.lp; have := a.mp; positivity : 0 < 64*m*L)]
    apply (Few.ceil_lower a.mp n).trans
    rw [Nat.mul_comm]
    have h : m ≤ 64*m*L := (show m ≤ 64*m by omega).trans
      (Nat.le_mul_of_pos_right _ a.lp)
    exact Nat.mul_le_mul_right _ h
  exact le.trans ((Few.ceil_upper n m).trans (by have := a.order; omega))

theorem limit (a : Phase n L m w) : rows m * quota n m L ≤ n := by
  have h := Nat.mul_le_mul_right (quota n m L) (show 2*rows m ≤ m by unfold rows; omega)
  linarith [a.qm]

theorem wide (a : Phase n L m w) (x : partners m ≤ p) (y : partners m ≤ q) :
    quota n m L ≤ p*q := by
  have lp := a.lp
  have mp := a.mp
  have l : L ≤ 8*partners m := by
    unfold partners
    have := a.large
    have := a.active
    omega
  rw [quota,ceilDiv_le_iff_le_mul (by positivity : 0 < 64*m*L)]
  apply a.power.trans
  have t := Nat.mul_le_mul (Nat.mul_le_mul (l.trans (Nat.mul_le_mul_left 8 x))
    (l.trans (Nat.mul_le_mul_left 8 y))) (Nat.mul_le_mul_right L a.active.le)
  linarith

theorem packing (a : Phase n L m w) :
    4*(quota n m L*m^2+Few.spectral m w*n) ≤ n*rate w*partners m := by
  have h : m ≤ 8*partners m := by have := a.up; unfold partners at *; omega
  have le := Nat.mul_le_mul_right m a.qm
  have r := Nat.mul_le_mul_left (n*w) h
  have s := Nat.le_mul_of_pos_right (n*m) a.wp
  unfold Few.spectral rate
  linarith [Nat.zero_le (n*m*w)]

theorem sufficient (a : Phase n L m w) :
    2^16*denominator n (budget w) (rate w) ≤ n*factor w := by
  have h := Nat.mul_le_mul_left n (Nat.le_self_pow (by decide : 2 ≠ 0) w)
  have f := Nat.le_mul_of_pos_right n a.wp
  unfold denominator loss budget rate factor
  linarith

theorem gain (a : Phase n L m w)
    (many : rows m * quota n m L * partners m ≤
      denominator n (budget w) (rate w) * j) : m ≤ factor w * L * j := by
  have x : m ≤ 128*rows m := by have := a.kp; unfold rows at *; omega
  have y : m ≤ 8*partners m := by have := a.up; unfold partners at *; omega
  have z : n ≤ quota n m L * (64*m*L) :=
    Few.ceil_lower (by have := a.mp; have := a.lp; positivity) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos a.np a.mp)
  linarith only [Nat.mul_le_mul_right (m*m) z,
    Nat.mul_le_mul_left (64*quota n m L*m*L) (Nat.mul_le_mul x y),
    Nat.mul_le_mul_left (2^16*m*L) many,Nat.mul_le_mul_right (m*L*j) a.sufficient]

theorem simple (a : Phase n L m w) (many : rows m ≤ 12*j) :
    m ≤ factor w * L * j := by
  have h : m ≤ 128*rows m := by have := a.kp; unfold rows at *; omega
  have wp := a.wp
  have low : 1536 ≤ factor w * L := by
    unfold factor
    exact (show 1536 ≤ 2^70 by decide).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos wp 2)).trans (Nat.le_mul_of_pos_right _ a.lp))
  exact (show m ≤ 1536*j by omega).trans (Nat.mul_le_mul_right _ low)

theorem clip (a : Phase n L m w) (many : m ≤ factor w * L * j) :
    m ≤ factor w * L * min (m-L) j := by
  rcases le_total (m-L) j with h | h
  · rw [min_eq_left h]
    have lo : 2 ≤ factor w := (show 2 ≤ 2^70 by decide).trans
      (Nat.le_mul_of_pos_right _ (pow_pos a.wp 2))
    have act := a.active
    have b := Nat.le_mul_of_pos_right L (by omega : 0 < m-L)
    have c := Nat.le_mul_of_pos_left (m-L) a.lp
    linarith [Nat.mul_le_mul_right (L*(m-L)) lo,Nat.sub_add_cancel act.le]
  rwa [min_eq_right h]

end Phase
end ModularGame.Many
