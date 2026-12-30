import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carry-free integer packing

Two nonnegative sequences are packed at a common power-of-two
radix. One integer product encodes all their linear convolution
coefficients. The operand lengths and the product length are
bounded in bits.
-/
open Finset
namespace ModularGame.Convolution

variable {m n a b w R : ℕ}

def lin {A : Type*} [Semiring A] (x : Fin m → A) (y : Fin n → A) (k : ℕ) :=
  ∑ i, ∑ j, if i.val+j.val=k then x i*y j else 0

def pack (R : ℕ) (x : Fin m → ℕ) := ∑ i, x i*R^i.val

def digit (R z k : ℕ) := z / R^k % R

theorem pack_head (x : Fin (m+1) → ℕ) :
    pack R x = x 0 + R*pack R (fun i => x i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem pack_lt {x : Fin m → ℕ} (p : 0 < R) (small : ∀ i, x i < R) :
    pack R x < R^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_head,pow_succ]
    apply Nat.lt_mul_of_div_lt _ p
    rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (small 0),zero_add]
    exact ih fun i => small i.succ

theorem pack_digit {x : Fin m → ℕ} (small : ∀ i, x i < R) (k : ℕ) (hk : k < m) :
    digit R (pack R x) k = x ⟨k,hk⟩ := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pack_head]
    cases k with
    | zero =>
      rw [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small 0)]
      rfl
    | succ k =>
      have pos := Nat.zero_lt_of_lt (small 0)
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (small 0),zero_add]
      exact ih (fun i => small i.succ) k (by omega)

theorem pack_mul (R : ℕ) (x : Fin m → ℕ) (y : Fin n → ℕ) :
    pack R x * pack R y =
      pack R (fun k : Fin (m+n) => lin x y k.val) := by
  unfold pack lin
  rw [sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=univ) (t:=(univ : Finset (Fin m)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=(univ : Finset (Fin (m+n))))]
  apply sum_congr rfl
  intro j _
  let k : Fin (m+n) := ⟨i.val+j.val,by omega⟩
  have cmp (t : Fin (m+n)) : i.val+j.val=t.val ↔ k=t := by
    change k.val=t.val ↔ _
    exact Fin.ext_iff.symm
  simp only [cmp,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  change _ = _ * R^(i.val+j.val)
  rw [pow_add]
  ring

def width (w a b : ℕ) := 2*w+a+b+1
def radix (w a b : ℕ) := 2^width w a b

variable {x : Fin m → ℕ} {y : Fin n → ℕ}

theorem radix_pos (w a b : ℕ) : 0 < radix w a b := Nat.pow_pos (by decide)

theorem digit_bound (mw : m ≤ 2^w) (nw : n ≤ 2^w)
    (hx : ∀ i, x i ≤ 2^a) (hy : ∀ j, y j ≤ 2^b) (k : ℕ) :
    lin x y k < radix w a b := by
  have bound : lin x y k ≤ m*(n*(2^a*2^b)) := by
    calc
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, 2^a*2^b :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by
          split
          · exact Nat.mul_le_mul (hx i) (hy j)
          exact Nat.zero_le _
      _ = _ := by simp
  apply lt_of_le_of_lt (bound.trans (Nat.mul_le_mul mw (Nat.mul_le_mul_right _ nw)))
  rw [← pow_add,← pow_add,← pow_add]
  unfold radix width
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem read_product (mw : m ≤ 2^w) (nw : n ≤ 2^w)
    (hx : ∀ i, x i ≤ 2^a) (hy : ∀ j, y j ≤ 2^b) {k : ℕ} (hk : k < m+n) :
    digit (radix w a b) (pack (radix w a b) x * pack (radix w a b) y) k =
      lin x y k := by
  rw [pack_mul]
  exact pack_digit (fun i => digit_bound mw nw hx hy i.val) k hk

theorem product_bits (w : ℕ) (hx : ∀ i, x i ≤ 2^a) (hy : ∀ j, y j ≤ 2^b) :
    pack (radix w a b) x < 2^(width w a b*m) ∧
    pack (radix w a b) y < 2^(width w a b*n) ∧
    pack (radix w a b) x * pack (radix w a b) y < 2^(width w a b*(m+n)) := by
  have px := pack_lt (x:=x) (radix_pos w a b)
    (fun i => (hx i).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold width; omega)))
  have py := pack_lt (x:=y) (radix_pos w a b)
    (fun i => (hy i).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold width; omega)))
  rw [pow_mul,pow_mul,pow_mul,pow_add]
  exact ⟨px,py,Nat.mul_lt_mul_of_lt_of_le px py.le (Nat.zero_lt_of_lt py)⟩

end ModularGame.Convolution
