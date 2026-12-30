import ModularGame.Convolution.Packing
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Signed multiplication with four packed products

The product table is independent of the requested output position.
The bit-length theorem for the nonnegative operands applies to
each sign separately.
-/
open Finset
namespace ModularGame.Convolution

variable {m n w a b : ℕ}

def part (s : Bool) (x : Fin m → ℤ) (i : Fin m) :=
  if s then (x i).toNat else (-(x i)).toNat

theorem part_exact (x : Fin m → ℤ) (i : Fin m) :
    x i=(part true x i:ℤ) - (part false x i:ℤ) := by
  simp only [part,ite_true,Bool.false_eq_true,ite_false]
  omega

theorem part_bound {x : Fin m → ℤ} (small : ∀ i, (x i).natAbs ≤ 2^a)
    (s : Bool) (i : Fin m) : part s x i ≤ 2^a := by
  have := small i
  unfold part
  split <;> omega

def four (w a b : ℕ) (x : Fin m → ℤ) (y : Fin n → ℤ) (s t : Bool) :=
  pack (radix w a b) (part s x) * pack (radix w a b) (part t y)

def signed (w a b : ℕ) (x : Fin m → ℤ) (y : Fin n → ℤ) (k : ℕ) :=
  let coeff := fun s t => (digit (radix w a b) (four w a b x y s t) k:ℤ)
  coeff true true - coeff true false - coeff false true + coeff false false

variable {x : Fin m → ℤ} {y : Fin n → ℤ}

theorem four_bits (w : ℕ) (hx : ∀ i, (x i).natAbs ≤ 2^a) (hy : ∀ i, (y i).natAbs ≤ 2^b)
    (s t : Bool) : four w a b x y s t < 2^(width w a b*(m+n)) :=
  (product_bits w (part_bound hx s) (part_bound hy t)).2.2

theorem signed_eq (mw : m ≤ 2^w) (nw : n ≤ 2^w)
    (hx : ∀ i, (x i).natAbs ≤ 2^a) (hy : ∀ i, (y i).natAbs ≤ 2^b)
    {k : ℕ} (hk : k < m+n) : signed w a b x y k = lin x y k := by
  have read (s t : Bool) := read_product mw nw (part_bound hx s) (part_bound hy t) hk
  unfold signed four
  simp only [read,lin,Nat.cast_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases eq : i.val+j.val=k
  · simp only [eq,ite_true,Nat.cast_mul]
    conv_rhs => rw [part_exact x i,part_exact y j]
    ring
  simp [eq]

end ModularGame.Convolution
