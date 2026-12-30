import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
The integer tableau used to compress interval weights. A column of the tableau consists
of the signed determinants in Cramer's rule. The pivot identities below hold for arbitrary
integer matrices. Only division by the old determinant requires nonsingularity.
-/

namespace ModularGame.Tableau
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Scaled coordinates of every column of the full problem in the current basis. -/
def Z (U : Matrix ι ι ℤ) (P : Matrix ι κ ℤ) : Matrix ι κ ℤ :=
  Matrix.of (fun i j => U.cramer (fun a => P a j) i)

variable (U : Matrix ι ι ℤ) (P : Matrix ι κ ℤ)

theorem initial : Z (1 : Matrix ι ι ℤ) P = P := by
  ext i j
  simp [Z]

theorem pivot_det (i : ι) (j : κ) :
    (U.updateCol i (fun a => P a j)).det = Z U P i j := rfl

theorem pivot_row (i : ι) (j k : κ) :
    Z (U.updateCol i (fun a => P a j)) P i k = Z U P i k := by
  rw [← pivot_det, ← pivot_det]
  congr 1
  ext a b
  by_cases h : b = i
  · subst b
    rw [updateCol_self, updateCol_self]
  · rw [updateCol_ne h, updateCol_ne h, updateCol_ne h]

private theorem cramer_mulVec {R : Type*} [CommRing R] (A : Matrix ι ι R) (y : ι → R) :
    A.cramer (A *ᵥ y) = A.det • y := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

private theorem change (i : ι) (x y : ι → ℤ) :
    U.updateCol i x *ᵥ y = U *ᵥ y + y i • (x - fun a => U a i) := by
  ext r
  change (∑ b, U.updateCol i x r b * y b) =
    (∑ b, U r b * y b) + y i * (x r - U r i)
  have e (b : ι) : U.updateCol i x r b * y b =
      U r b * y b + (if b = i then y i * (x r - U r i) else 0) := by
    by_cases h : b = i
    · subst b
      rw [updateCol_self, ite_eq_left rfl]
      ring
    · rw [updateCol_ne h, ite_eq_right h, add_zero]
  simp [e, sum_add_distrib]

/-- The cross-multiplied fraction-free update for every row except the pivot row. -/
theorem pivot_entry (i : ι) (j k : κ) {a : ι} (ha : a ≠ i) :
    U.det * Z (U.updateCol i (fun r => P r j)) P a k =
      Z U P i j * Z U P a k - Z U P a j * Z U P i k := by
  have e := congrArg U.cramer
    (mulVec_cramer (U.updateCol i (fun r => P r j)) (fun r => P r k))
  rw [change, map_add, cramer_mulVec, map_smul, map_sub,
    cramer_row_self U _ i (fun _ => rfl), map_smul, pivot_det] at e
  have h := congrFun e a
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne ha,
    sub_zero, Pi.smul_apply] at h
  change U.det * Z (U.updateCol i (fun r => P r j)) P a k +
    Z (U.updateCol i (fun r => P r j)) P i k * Z U P a j = Z U P i j * Z U P a k at h
  rw [pivot_row, mul_comm (Z U P i k)] at h
  exact eq_sub_of_add_eq h

theorem exact_dvd (i : ι) (j k : κ) {a : ι} (ha : a ≠ i) :
    U.det ∣ Z U P i j * Z U P a k - Z U P a j * Z U P i k :=
  ⟨_, (pivot_entry U P i j k ha).symm⟩

theorem pivot_quot (i : ι) (j k : κ) {a : ι} (ha : a ≠ i) (nz : U.det ≠ 0) :
    (Z U P i j * Z U P a k - Z U P a j * Z U P i k) / U.det =
      Z (U.updateCol i (fun r => P r j)) P a k := by
  rw [← pivot_entry U P i j k ha, Int.mul_ediv_cancel_left _ nz]

/-- Rates of the basic coordinates when the incoming coordinate grows at unit speed. -/
theorem slope (j : κ) (nz : U.det ≠ 0) (a : ι) :
    ∑ b, (U a b : ℚ) * (-(Z U P b j : ℚ) / (U.det : ℚ)) = -(P a j : ℚ) := by
  have e : ∑ b, U a b * Z U P b j = U.det * P a j :=
    congrFun (mulVec_cramer U (fun r => P r j)) a
  have e' : ∑ b, (U a b : ℚ) * (Z U P b j : ℚ) = (U.det : ℚ) * (P a j : ℚ) := by
    exact_mod_cast e
  simp only [← mul_div_assoc, mul_neg, ← sum_div, sum_neg_distrib, e']
  rw [neg_div, mul_div_cancel_left₀ _ (by exact_mod_cast nz)]

private theorem scaled_vector (b : ι → ℤ) (y : ι → ℚ)
    (e : ∀ a, ∑ r, (U a r : ℚ) * y r = (b a : ℚ)) (i : ι) :
    (U.det : ℚ) * y i = (U.cramer b i : ℚ) := by
  let A := U.map (fun x => (x : ℚ))
  have h : A *ᵥ y = fun a => (b a : ℚ) := funext e
  have c := congrFun (cramer_mulVec A y) i
  rw [h, cramer_apply, Pi.smul_apply, smul_eq_mul] at c
  rw [Int.cast_det, cramer_apply, Int.cast_det]
  refine c.symm.trans ?_
  congr 1
  ext a r
  rw [Matrix.map_apply, updateCol_apply, updateCol_apply]
  split <;> rfl

theorem scaled (i : ι) (j : κ) (y : ι → ℚ)
    (e : ∀ a, ∑ b, (U a b : ℚ) * y b = (P a j : ℚ)) :
    (U.det : ℚ) * y i = (Z U P i j : ℚ) :=
  scaled_vector U (fun a => P a j) y e i

/-- A common denominator of the right-hand side grows by at most the determinant
factor, irrespective of how many pivots have already occurred at this level. -/
theorem integral (y : ι → ℚ) (Q : ℤ)
    (rhs : ∀ a, ∃ z : ℤ, (Q : ℚ) * (∑ b, (U a b : ℚ) * y b) = (z : ℚ)) (i : ι) :
    ∃ z : ℤ, ((Q * U.det : ℤ) : ℚ) * y i = (z : ℚ) := by
  choose b hb using rhs
  have h (a : ι) : ∑ r, (U a r : ℚ) * ((Q : ℚ) * y r) = (b a : ℚ) := by
    rw [← hb, Finset.mul_sum]
    exact sum_congr rfl fun r _ => mul_left_comm _ _ _
  refine ⟨U.cramer b i, ?_⟩
  rw [Int.cast_mul, mul_assoc, mul_left_comm]
  exact scaled_vector U b (fun r => (Q : ℚ) * y r) h i

end ModularGame.Tableau
