import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Numbering the roots of unity

Although the canonical exponent is defined by a uniqueness proof, its
update at a digit is modular arithmetic. No search in a root table is
needed when the exponent is supplied.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

def ω (d : ℕ) := Complex.exp (2 * Real.pi * Complex.I / d)

variable {m n : ℕ} {z : ℂ}

theorem primitive (p : 0 < n) : IsPrimitiveRoot (ω n) n :=
  Complex.isPrimitiveRoot_exp n p.ne'

@[simp] theorem ω_ne (n : ℕ) : ω n ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem ω_norm (n : ℕ) : ‖ω n‖ = 1 := by
  unfold ω
  rw [show 2*(Real.pi:ℂ)*Complex.I/n = (↑(2*Real.pi/n:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ω_left (mp : 0 < m) (n : ℕ) : ω (m*n)^m = ω n := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have ne : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr mp.ne'
  rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ ne]

theorem ω_right (np : 0 < n) (m : ℕ) : ω (m*n)^n = ω m := by
  rw [Nat.mul_comm,ω_left np]

theorem ω_reduce (p : 0 < n) (a : ℕ) : ω n^(a%n) = ω n^a := by
  calc
    _ = ω n^(a%n+n*(a/n)) := by rw [pow_add,pow_mul,(primitive p).pow_eq_one,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem numbered (p : 0 < n) (h : z^n=1) :
    ∃ i : Fin n, ω n^i.val=z := by
  let : NeZero n := ⟨p.ne'⟩
  obtain ⟨i,hi,eq⟩ := (primitive p).eq_pow_of_pow_eq_one h
  exact ⟨⟨i,hi⟩,eq⟩

abbrev Dual (G : Type*) [AddCommGroup G] := AddChar G ℂ

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem finite_value (χ : Dual G) (x : G) : χ x ^ Fintype.card G=1 := by
  rw [← χ.map_nsmul_eq_pow,card_nsmul_eq_zero,χ.map_zero_eq_one]

def code (χ : Dual G) (x : G) : Fin (Fintype.card G) :=
  (numbered Fintype.card_pos (finite_value χ x)).choose

theorem decode (χ : Dual G) (x : G) : ω (Fintype.card G)^(code χ x).val=χ x :=
  (numbered Fintype.card_pos (finite_value χ x)).choose_spec

theorem code_eq (χ : Dual G) (x : G) (a : ℕ) (eq : χ x=ω (Fintype.card G)^a) :
    (code χ x).val = a % Fintype.card G := by
  have hp : 0 < Fintype.card G := Fintype.card_pos
  apply (primitive hp).pow_inj (code χ x).isLt (Nat.mod_lt _ hp)
  rw [decode,ω_reduce hp,eq]

end ModularGame.Convolution
