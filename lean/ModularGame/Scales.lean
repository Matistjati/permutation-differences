import ModularGame.DirectTail
import Mathlib.Algebra.Order.Floor.Div

/-!
# Scales in the few-value construction

The integer L is the fourth root rounded up, u the ceiling of n/L²,
and m the current number of holes. The inequalities used below also
hold when these scales are rounded in other ways satisfying Stage.
-/
namespace ModularGame.Few

variable {n L u m d Q R : ℕ}

structure Stage (n L u m : ℕ) : Prop where
  large : 32 ≤ L
  root : L^4 ≤ 16*n
  lower : n ≤ u*L^2
  upper : u ≤ L^2
  active : 2*L < m
  initial : m ≤ u

def scale (L u m : ℕ) := (u*L) ⌈/⌉ m

def cap (L m : ℕ) := m ⌈/⌉ L

def copies (Q d : ℕ) := Q ⌈/⌉ d

theorem ceil_lower (dp : 0 < d) (Q : ℕ) : Q ≤ (Q ⌈/⌉ d)*d := by
  rw [Nat.mul_comm]
  exact (ceilDiv_le_iff_le_mul dp).mp le_rfl

theorem ceil_upper (Q d : ℕ) : (Q ⌈/⌉ d)*d ≤ Q+d := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem ceil_pos (dp : 0 < d) (qp : 0 < Q) : 0 < Q ⌈/⌉ d :=
  Nat.pos_of_mul_pos_right (qp.trans_le (ceil_lower dp Q))

theorem rounded (large : 32 ≤ L) (lo : (L-1)^4 < n) (hi : n ≤ L^4)
    (active : 2*L < m) (initial : m ≤ n ⌈/⌉ (L^2)) :
    Stage n L (n ⌈/⌉ (L^2)) m := by
  have lp : 0 < L := by omega
  have sq : 0 < L^2 := by positivity
  have le := Nat.pow_le_pow_left (show L ≤ 2*(L-1) by omega) 4
  rw [mul_pow] at le
  refine ⟨large,le.trans (Nat.mul_le_mul_left 16 lo.le),ceil_lower sq n,?_,active,initial⟩
  rw [ceilDiv_le_iff_le_mul sq,← pow_add]
  exact hi

namespace Stage

theorem lp (w : Stage n L u m) : 0 < L := by have := w.large; omega

theorem mp (w : Stage n L u m) : 0 < m := by have := w.active; omega

theorem np (w : Stage n L u m) : 0 < n :=
  Nat.pos_of_mul_pos_left ((pow_pos w.lp 4).trans_le w.root)

theorem two (w : Stage n L u m) : 2 ≤ m := by
  have := w.active
  have := w.large
  omega

theorem ml (w : Stage n L u m) : L ≤ m := by have := w.active; omega

theorem square (w : Stage n L u m) : u^2 ≤ 16*n := by
  have t := Nat.pow_le_pow_left w.upper 2
  rw [← pow_mul] at t
  exact t.trans w.root

theorem cap_bounds (w : Stage n L u m) : m ≤ cap L m * L ∧ cap L m ≤ L := by
  refine ⟨ceil_lower w.lp m,?_⟩
  rw [cap,ceilDiv_le_iff_le_mul w.lp,← sq]
  exact w.initial.trans w.upper

theorem q_lower (w : Stage n L u m) : u*L ≤ scale L u m * m := ceil_lower w.mp _

theorem q_upper (w : Stage n L u m) : scale L u m * m ≤ 2*u*L := by
  have le := w.initial.trans (Nat.le_mul_of_pos_right u w.lp)
  exact (ceil_upper (u*L) m).trans (by linarith)

theorem q_le (w : Stage n L u m) : scale L u m ≤ u := by
  rw [scale,ceilDiv_le_iff_le_mul w.mp,Nat.mul_comm m]
  exact Nat.mul_le_mul_left _ w.ml

theorem q_ge (w : Stage n L u m) : L ≤ scale L u m := by
  apply Nat.le_of_mul_le_mul_right _ w.mp
  rw [Nat.mul_comm L]
  exact (Nat.mul_le_mul_right _ w.initial).trans w.q_lower

theorem qp (w : Stage n L u m) : 0 < scale L u m := w.lp.trans_le w.q_ge

theorem scale_small (w : Stage n L u m) : m * scale L u m ≤ n := by
  have a := Nat.mul_le_mul_right (32*L) w.upper
  have b := Nat.mul_le_mul_right (L^3) w.large
  have e := w.root
  have z := w.q_upper
  linarith

theorem initial_small (w : Stage n L u m) : m*u ≤ 16*n := by
  exact (Nat.mul_le_mul_right _ w.initial).trans (by rw [← sq]; exact w.square)

theorem room (w : Stage n L u m) (large : L ≤ d) (small : d ≤ scale L u m) :
    0 < copies (scale L u m) d ∧ scale L u m ≤ copies (scale L u m) d*d ∧
    copies (scale L u m) d*d ≤ 2*scale L u m := by
  have dp := w.lp.trans_le large
  exact ⟨ceil_pos dp w.qp,ceil_lower dp _,(ceil_upper _ _).trans (by omega)⟩

theorem copies_sq (w : Stage n L u m) (large : L ≤ d)
    (size : R*d ≤ 2*scale L u m) : R^2 ≤ 4*d*m := by
  have dp := w.lp.trans_le large
  have le : R ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_right _ dp
    have e := size.trans (Nat.mul_le_mul_left 2 (w.q_le.trans w.upper))
    have f := Nat.mul_le_mul_left L large
    linarith
  have a := Nat.pow_le_pow_left le 2
  have b := Nat.mul_le_mul large w.ml
  linarith

theorem copies_mass (w : Stage n L u m) (large : L ≤ d)
    (size : R*d ≤ 2*scale L u m) : R^2*d*m ≤ 128*n := by
  apply Nat.le_of_mul_le_mul_right _ (w.lp.trans_le large)
  have a := Nat.mul_le_mul_right m (Nat.pow_le_pow_left size 2)
  have b := Nat.mul_le_mul w.q_le w.q_upper
  have c := Nat.mul_le_mul_right L w.square
  have e := Nat.mul_le_mul_left n large
  linarith

theorem normalized (w : Stage n L u m) (large : L ≤ d)
    (size : R*d ≤ 2*scale L u m) :
    R^2 * (1 + (d*m^2) ⌈/⌉ n) ≤ 256*d*m := by
  apply Nat.le_of_mul_le_mul_right _ w.np
  have a := Nat.mul_le_mul_left (R^2) (ceil_upper (d*m^2) n)
  have b := Nat.mul_le_mul_right m (w.copies_mass large size)
  have c := Nat.mul_le_mul_right n (w.copies_sq large size)
  have e := Nat.mul_le_mul_right (m*n) (w.lp.trans_le large)
  change 1 * (m*n) ≤ d * (m*n) at e
  have nn := Nat.zero_le (d*m*n)
  linarith

end Stage
end ModularGame.Few
