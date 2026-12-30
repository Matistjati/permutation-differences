import ModularGame.Convolution.Signed
import ModularGame.Convolution.Dyadic

/-!
# Linear convolution on the complex dyadic grid

Four real products, each using four pairs of signs, produce a fixed
table of sixteen integer products. Any output coefficient can then
be read from the table. The packed operands are independent of the
coefficient requested.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

def Box (p a : ℕ) (z : ℂ) := Scaled p z ∧ ‖z‖ ≤ 2^a

variable {m n p q a b w : ℕ} {u z : ℂ}

theorem Box.bits (h : Box p a z) (s : Bool) : (word p s z).natAbs ≤ 2^(p+a) :=
  h.1.bits h.2 s

theorem Box.mul (hu : Box p a u) (hz : Box q b z) : Box (p+q) (a+b) (u*z) :=
  ⟨hu.1.mul hz.1,by
    rw [norm_mul,pow_add]
    exact mul_le_mul hu.2 hz.2 (norm_nonneg _) (by positivity)⟩

open scoped ComplexConjugate in
theorem Box.conj (h : Box p a z) : Box p a (conj z) := ⟨h.1.conj,by simpa using h.2⟩

theorem Box.mono (h : Box p a z) (le : a ≤ b) : Box p b z :=
  ⟨h.1,h.2.trans (pow_le_pow_right₀ (by norm_num) le)⟩

theorem box_sum {I : Type*} [Fintype I] (size : Fintype.card I ≤ 2^w) {f : I → ℂ}
    (h : ∀ i, Box p a (f i)) : Box p (a+w) (∑ i, f i) := by
  refine ⟨scaled_sum _ _ (fun i _ => (h i).1),?_⟩
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => (h i).2)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by positivity)

abbrev Products := Bool → Bool → Bool → Bool → ℕ

def products (w p q a b : ℕ) (x : Fin m → ℂ) (y : Fin n → ℂ) : Products :=
  fun i j => four w (p+a) (q+b) (fun u => word p i (x u)) (fun v => word q j (y v))

def obtainWord (R : ℕ) (T : Products) (k : ℕ) (i j : Bool) : ℤ :=
  let coeff := fun s t => (digit R (T i j s t) k:ℤ)
  coeff true true - coeff true false - coeff false true + coeff false false

def readTable (R p : ℕ) (T : Products) (k : ℕ) : ℂ :=
  let h := obtainWord R T k
  pair p (h true true - h false false) (h true false + h false true)

variable {x : Fin m → ℂ} {y : Fin n → ℂ}

theorem packed_size (w : ℕ) (hx : ∀ i, Box p a (x i)) (hy : ∀ j, Box q b (y j))
    (i j s t : Bool) :
    products w p q a b x y i j s t < 2^(width w (p+a) (q+b) * (m+n)) :=
  four_bits w (fun u => (hx u).bits i) (fun v => (hy v).bits j) s t

theorem packed_exact (mw : m ≤ 2^w) (nw : n ≤ 2^w)
    (hx : ∀ i, Box p a (x i)) (hy : ∀ j, Box q b (y j))
    {k : ℕ} (hk : k < m+n) :
    readTable (radix w (p+a) (q+b)) (p+q) (products w p q a b x y) k =
      lin x y k := by
  have line (i j : Bool) : obtainWord (radix w (p+a) (q+b)) (products w p q a b x y) k i j =
      lin (fun u => word p i (x u)) (fun v => word q j (y v)) k :=
    signed_eq mw nw (fun u => (hx u).bits i) (fun v => (hy v).bits j) hk
  apply Complex.ext
  all_goals
    simp only [readTable,pair,line]
    rw [div_eq_iff (by positivity)]
    simp only [lin,Int.cast_sub,Int.cast_add,Int.cast_sum,Complex.re_sum,Complex.im_sum,
      ← sum_sub_distrib,← sum_add_distrib,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases eq : i.val+j.val=k
    · simp [eq,(hx i).1.read,(hy j).1.read,coord,Complex.mul_re,Complex.mul_im,pow_add]
      ring
    simp [eq]

end ModularGame.Convolution
