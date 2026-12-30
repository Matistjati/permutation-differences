import ModularGame.WalkSpectrum

/-!
# Short walks from reflected starts

The first label is added to the starting source. Subsequent labels
are added after undoing the same permutation at each step.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {μ : G → ℝ} {σ : Equiv.Perm G} {s j : ℕ} {R : Finset G}
  {E : Finset (AddChar G ℂ)} {B : ℝ}

def short (μ : G → ℝ) (σ : Equiv.Perm G) (j : ℕ) :=
  jump μ * (step μ σ)^j

theorem short_bi (q : Flow.Kernel s μ) (σ : Equiv.Perm G) (j : ℕ) :
    Bi (short μ σ j) :=
  (jump_bi q).product ((step_bi q σ).power j)

theorem Exceptions.row_bound (q : Flow.Kernel s μ) (few : Exceptions μ E)
    (time : Fintype.card G ≤ 2^j) (σ : Equiv.Perm G) (i : G) :
    quad ((short μ σ j).row i) ≤ (1+2*E.card)/(Fintype.card G:ℝ) := by
  let v := (jump μ).row i
  have bi := jump_bi q
  have law : Subprob v := ⟨bi.nn i,(bi.row i).le⟩
  have small : quad v ≤ 1 := by
    simpa using law.small (s:=1) (fun u => by simpa [v] using bi.entry i u)
  have size : (Fintype.card G:ℝ) ≤ 2^j := by exact_mod_cast time
  have le : Fintype.card G * quad v / 2^j ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) small).trans size
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),mul_comm,short,row_mul_eq_vecMul_row]
  exact (few.iterate q σ law j).trans (add_le_add_left le _)

theorem Exceptions.reflected (q : Flow.Kernel s μ) (few : Exceptions μ E)
    (time : Fintype.card G ≤ 2^j) (σ : Equiv.Perm G)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B) :
    (∑ h, quad (started R (short μ σ j) h))/(Fintype.card G:ℝ) ≤
      (R.card^2 + B*(1+2*E.card))/(Fintype.card G:ℝ) := by
  have m := short_bi q σ j
  have upper := virtual_energy flat bp m.nn (fun k => (m.col k).le)
    (few.row_bound q time σ)
  exact upper.trans_eq (by ring)

end ModularGame.Smooth
