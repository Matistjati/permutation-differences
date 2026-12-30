import ModularGame.Blend.TableauBounds
import ModularGame.Blend.Pivot.Price

/-!
The bit bounds use the current basis determinant once per level. In particular every
state within the level satisfies the same bound, independently of the number of processed
columns. The common denominator is signed so it can be passed directly to the next level.
-/

namespace ModularGame.Blend.Pivot
open Finset

/-- A signed, nonzero common denominator after t levels. Here w bounds the bit length
of twice the input size and d is the row dimension. -/
def Fits (d w t : ℕ) (Q : ℤ) := Q ≠ 0 ∧ Q.natAbs ≤ 2 ^ (w + 2 * d * w * t)

variable {Q D : ℤ} {d w t n : ℕ}

theorem Fits.start (d : ℕ) (nz : Q ≠ 0) (small : Q.natAbs ≤ n) (word : 2 * n ≤ 2 ^ w) :
    Fits d w 0 Q :=
  ⟨nz, by simp only [mul_zero, add_zero]; omega⟩

theorem Fits.next (old : Fits d w t Q) (nz : D ≠ 0) (bound : D.natAbs ≤ d.factorial * n ^ d)
    (dim : d ≤ 2 * n) (word : 2 * n ≤ 2 ^ w) : Fits d w (t+1) (Q*D) := by
  refine ⟨mul_ne_zero old.1 nz, ?_⟩
  rw [Int.natAbs_mul]
  refine (Nat.mul_le_mul old.2 (bound.trans (Tableau.entry_bits dim word))).trans_eq ?_
  rw [← pow_add]
  congr 1
  ring

theorem Fits.finish (fit : Fits d w t Q) (depth : t ≤ w) :
    Q.natAbs ≤ 2 ^ ((2 * d + 1) * w^2) := by
  apply fit.2.trans
  apply Nat.pow_le_pow_right (by decide)
  have ws : w ≤ w ^ 2 := by nlinarith
  exact (Nat.add_le_add ws (Nat.mul_le_mul_left (2 * d * w) depth)).trans_eq (by ring)

/-- Writing a weight in the unit interval over its common denominator needs no
extra magnitude bits for its numerator. -/
theorem Over.bounded {z : ℚ} (h : Over Q z) (box : |z| ≤ 1) :
    ∃ a : ℤ, (Q : ℚ)*z = (a : ℚ) ∧ a.natAbs ≤ Q.natAbs := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ha, ?_⟩
  have b : |(a : ℚ)| ≤ |(Q : ℚ)| := by
    rw [← ha, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) box
  have c : |a| ≤ |Q| := by exact_mod_cast b
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at c
  exact_mod_cast c

variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  {P : Matrix I J ℤ} {b : I → J} {x h u : J → ℚ} {S : Finset J}

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem columns (P : Matrix I J ℤ) (b : I → J) : Tableau.Columns (square P b) P :=
  fun i => ⟨b i, fun _ => rfl⟩

/-- Bit bound for the complete weight vector of any intermediate state. -/
theorem State.bits (q : State P h u S b x) (width : ∀ j, h j = 0 ∨ h j = 1)
    (given : ∀ j, Over Q (u j)) (cap : ∀ a j, (P a j).natAbs ≤ n)
    (dim : Fintype.card I ≤ 2*n) (word : 2*n ≤ 2^w) (old : Fits (Fintype.card I) w t Q) :
    Fits (Fintype.card I) w (t+1) (Q*(square P b).det) ∧
      ∀ j, ∃ z : ℤ, ((Q*(square P b).det : ℤ) : ℚ) * x j = (z : ℚ) ∧
        z.natAbs ≤ (Q*(square P b).det).natAbs := by
  have det := Tableau.det_bound _ ((columns P b).bound cap)
  refine ⟨old.next q.nonsing det dim word, fun j => ?_⟩
  apply (q.denominator width given j).bounded
  rw [abs_of_nonneg (q.box j).1]
  exact (q.box j).2.trans (by rcases width j with lo | hi <;> simp [*])

end ModularGame.Blend.Pivot
