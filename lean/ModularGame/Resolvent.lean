import ModularGame.Stochastic

/-!
# Resolvents of finite Markov chains

A minimum principle gives both invertibility and nonnegativity of
the inverse for all nonnegative parameters. No irreducibility or
aperiodicity is needed.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [DecidableEq G] {P Q : Matrix G G ℝ}
  {v u : G → ℝ} {J : ℝ}

def op (P : Matrix G G ℝ) (J : ℝ) := 1 + J • (1-P)

def resolvent (P : Matrix G G ℝ) (J : ℝ) := (op P J)⁻¹

theorem op_col (P : Matrix G G ℝ) (J : ℝ) (v : G → ℝ) :
    op P J *ᵥ v = v + J • (v - P *ᵥ v) := by
  rw [op,add_mulVec,one_mulVec,smul_mulVec,sub_mulVec,one_mulVec]

theorem op_row (P : Matrix G G ℝ) (J : ℝ) (v : G → ℝ) :
    v ᵥ* op P J = v + J • (v - v ᵥ* P) := by
  rw [op,vecMul_add,vecMul_one,vecMul_smul,vecMul_sub,vecMul_one]

namespace Bi

theorem minimum (r : Bi P) (jp : 0 ≤ J)
    (h : ∀ i, 0 ≤ (op P J *ᵥ v) i) (j : G) : 0 ≤ v j := by
  obtain ⟨i,_,least⟩ := exists_min_image univ v ⟨j,mem_univ _⟩
  have min := r.lower v i (fun k => least k (mem_univ k))
  have hi := h i
  rw [op_col,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at hi
  have h := mul_nonpos_of_nonneg_of_nonpos jp (sub_nonpos.mpr min)
  exact le_trans (by linarith only [hi,h] : 0 ≤ v i) (least j (mem_univ _))

theorem reflect_le (r : Bi P) (jp : 0 ≤ J) (h : op P J *ᵥ v ≤ op P J *ᵥ u) :
    v ≤ u := by
  have le : ∀ i, 0 ≤ (op P J *ᵥ (u-v)) i := by
    intro i
    rw [mulVec_sub,Pi.sub_apply]
    exact sub_nonneg.mpr (h i)
  intro j
  exact sub_nonneg.mp (r.minimum jp le j)

theorem invertible (r : Bi P) (jp : 0 ≤ J) : IsUnit (op P J).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  exact fun _ _ e => le_antisymm (r.reflect_le jp e.le) (r.reflect_le jp e.ge)

theorem left (r : Bi P) (jp : 0 ≤ J) : resolvent P J * op P J = 1 :=
  nonsing_inv_mul _ (r.invertible jp)

theorem right (r : Bi P) (jp : 0 ≤ J) : op P J * resolvent P J = 1 :=
  mul_nonsing_inv _ (r.invertible jp)

theorem solve (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    op P J *ᵥ (resolvent P J *ᵥ v) = v := by
  rw [mulVec_mulVec,r.right jp,one_mulVec]

theorem solve_row (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    (v ᵥ* resolvent P J) ᵥ* op P J = v := by
  rw [vecMul_vecMul,r.left jp,vecMul_one]

theorem inverse (r : Bi P) (jp : 0 ≤ J) : Bi (resolvent P J) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have le : ∀ k, 0 ≤ (op P J *ᵥ (resolvent P J *ᵥ Pi.single j 1)) k := by
      intro k
      rw [r.solve jp,Pi.single_apply]
      split <;> simp
    have h := r.minimum jp le i
    rw [mulVec_single_one] at h
    exact h
  · have eq : op P J *ᵥ 1 = 1 := by rw [op_col,r.rows,sub_self,smul_zero,add_zero]
    calc
      _ = resolvent P J *ᵥ (op P J *ᵥ 1) := by rw [eq]
      _ = _ := by rw [mulVec_mulVec,r.left jp,one_mulVec]
  · have eq : 1 ᵥ* op P J = 1 := by rw [op_row,r.cols,sub_self,smul_zero,add_zero]
    calc
      _ = (1 ᵥ* op P J) ᵥ* resolvent P J := by rw [eq]
      _ = _ := by rw [vecMul_vecMul,r.right jp,vecMul_one]

end Bi
end ModularGame.Smooth
