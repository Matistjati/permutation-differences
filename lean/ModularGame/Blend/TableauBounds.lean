import ModularGame.Blend.Tableau
import Mathlib.Data.Int.NatAbs

/-!
Numerical bounds for the fraction-free tableau. All bounds below use integer absolute
values. The powers of two bound the accumulated denominator across compression levels.
-/

namespace ModularGame.Tableau
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable (U : Matrix ι ι ℤ) (P : Matrix ι κ ℤ)

/-- The columns of the current basis may be read directly from the problem. -/
def Columns (U : Matrix ι ι ℤ) (P : Matrix ι κ ℤ) : Prop :=
  ∀ i, ∃ j, ∀ a, U a i = P a j

omit [Fintype ι] in
theorem Columns.pivot {U : Matrix ι ι ℤ} {P : Matrix ι κ ℤ} (h : Columns U P)
    (i : ι) (j : κ) : Columns (U.updateCol i (fun a => P a j)) P := by
  intro b
  by_cases e : b = i
  · subst b
    exact ⟨j, fun _ => updateCol_self⟩
  · obtain ⟨k, hk⟩ := h b
    exact ⟨k, fun a => (updateCol_ne e).trans (hk a)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Columns.bound {U : Matrix ι ι ℤ} {P : Matrix ι κ ℤ} (h : Columns U P)
    {n : ℕ} (p : ∀ a j, (P a j).natAbs ≤ n) (a b : ι) : (U a b).natAbs ≤ n := by
  obtain ⟨k, hk⟩ := h b
  rw [hk]
  exact p a k

/-- Uniform determinant bound including the empty determinant. -/
theorem det_bound {n : ℕ} (u : ∀ a b, (U a b).natAbs ≤ n) :
    U.det.natAbs ≤ (Fintype.card ι).factorial * n ^ Fintype.card ι := by
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, n ^ Fintype.card ι := by
      refine sum_le_sum fun σ _ => ?_
      rw [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul]
      change Int.natAbsHom (∏ i, U (σ i) i) ≤ _
      rw [map_prod]
      exact (prod_le_prod (s := univ) (g := fun _ => n)
        (fun i _ => u (σ i) i)).trans_eq (by simp)
    _ = _ := by simp [Fintype.card_perm]

theorem Z_bound {n : ℕ} (h : Columns U P) (p : ∀ a j, (P a j).natAbs ≤ n)
    (i : ι) (j : κ) :
    (Z U P i j).natAbs ≤ (Fintype.card ι).factorial * n ^ Fintype.card ι := by
  rw [← pivot_det]
  exact det_bound _ ((h.pivot i j).bound p)

/-- The numerator, before the exact division in a nonpivot row. -/
theorem numerator_bound {n : ℕ} (h : Columns U P) (p : ∀ a j, (P a j).natAbs ≤ n)
    (i a : ι) (j k : κ) :
    (Z U P i j * Z U P a k - Z U P a j * Z U P i k).natAbs ≤
      2 * ((Fintype.card ι).factorial * n ^ Fintype.card ι)^2 := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, two_mul, pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul (Z_bound U P h p i j) (Z_bound U P h p a k))
    (Nat.mul_le_mul (Z_bound U P h p a j) (Z_bound U P h p i k))

/-- Divisibility form of the common-denominator invariant. -/
theorem denominator (y : ι → ℚ) (Q : ℕ)
    (rhs : ∀ a, (∑ b, (U a b : ℚ) * y b).den ∣ Q) (i : ι) :
    (y i).den ∣ Q * U.det.natAbs := by
  have h (a : ι) : ∃ z : ℤ,
      ((Q : ℤ) : ℚ) * (∑ b, (U a b : ℚ) * y b) = (z : ℚ) := by
    obtain ⟨r, hr⟩ := rhs a
    refine ⟨(r : ℤ) * (∑ b, (U a b : ℚ) * y b).num, ?_⟩
    rw [hr, Int.cast_natCast, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm _ (r : ℚ), mul_assoc, Rat.den_mul_eq_num]
  obtain ⟨z, hz⟩ := integral U y Q h i
  let D : ℤ := Q * U.det
  have ex : ((y i).den : ℤ) ∣ D := by
    by_cases zero : D = 0
    · rw [zero]
      exact dvd_zero _
    have eq : y i = Rat.divInt z D := by
      rw [Rat.divInt_eq_div, eq_div_iff_mul_eq (by exact_mod_cast zero), mul_comm]
      exact hz
    rw [eq]
    exact Rat.den_dvd _ _
  simpa only [D, Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ex

/-- One determinant or tableau entry needs at most one more magnitude bit than
twice the dimension times the bit bound on a row or column entry. -/
theorem entry_bits {n d w : ℕ} (dim : d ≤ 2 * n) (width : 2 * n ≤ 2 ^ w) :
    d.factorial * n ^ d ≤ 2 ^ (2 * d * w) := by
  have nd := Nat.pow_le_pow_left (le_trans (show n ≤ 2 * n by omega) width) d
  have dd := (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left (dim.trans width) d)
  refine (Nat.mul_le_mul dd nd).trans_eq ?_
  rw [← pow_add, ← pow_mul]
  congr 1
  ring

/-- Reusing the final common denominator once per level, with dimensions bounded by
d and at most one final determinant factor per level. -/
theorem level_bits {n d w : ℕ} (dim : d ≤ 2 * n) (width : 2 * n ≤ 2 ^ w)
    (Q : ℕ → ℕ) (start : Q 0 ≤ 2 ^ w) (t : ℕ)
    (step : ∀ r < t, Q (r+1) ≤ Q r * (d.factorial * n ^ d)) :
    Q t ≤ 2 ^ (w + 2 * d * w * t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    refine (step t (Nat.lt_succ_self _)).trans ?_
    have ht := ih (fun r hr => step r (Nat.lt_succ_of_lt hr))
    refine (Nat.mul_le_mul ht (entry_bits dim width)).trans_eq ?_
    rw [← pow_add]
    congr 1
    ring

end ModularGame.Tableau
