import ModularGame.Template.Finish
import ModularGame.Template.Checking
import ModularGame.Template.Overhead

/-!
# Template correction at the fifth-root scales

The main entry points are Template.correct for a state satisfying
Within, Template.from_matching for an indexed partial assignment,
and Template.Scales.standard for rounding the global parameters.
Each execution has an explicit law. The block may be restarted
independently after a failure. The success and charge limits are
recorded in Correction.account.
-/
namespace ModularGame.Template
open Hierarchy

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Fintype I] [DecidableEq I] {P : Problem G} {M : State G}
  {l : Law (State G)} {x : I → G} {Λ : ℕ}

theorem Correction.work (q : Correction P M x l) (wp : 1024 ≤ P.w)
    (base : P.w^200 ≤ Λ) (z : P.Z = Λ^2*P.w^54) :
    meanFee P l ≤ (Λ:ℝ)^5*Fintype.card G*P.L := by
  apply q.account.bound.trans
  rw [z]
  have low : (overhead P.w (Λ^2*P.w^54):ℝ) ≤ (Λ:ℝ)^5 := by
    exact_mod_cast overhead_le wp base
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem standard_correct (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i=0)
    (counts : P.g = freq Finset.univ x) (ok : Within P M)
    (wp : 1024 ≤ P.w) (base : P.w^200 ≤ Λ) (z : P.Z = Λ^2*P.w^54) :
    ∃ l, Correction P M x l ∧ meanFee P l ≤ (Λ:ℝ)^5*Fintype.card G*P.L ∧
      ∃ a b : I ≃ G, ∀ i, x i = a i + b i := by
  obtain ⟨l,q⟩ := correct size zero counts ok
  exact ⟨l,q,q.work wp base z,q.result⟩

end ModularGame.Template
