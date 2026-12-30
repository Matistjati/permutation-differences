import ModularGame.Resolvent

/-!
# Comparing a geometric continuation with a fixed quadratic form

The Gram matrix determines the upper bound. Permuting the rows of
the original transition matrix leaves this Gram matrix unchanged.
Completing a square replaces a weighted Cauchy--Schwarz step.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] {P : Matrix G G ℝ} {J : ℝ} {v u : G → ℝ}

def form (B : Matrix G G ℝ) (v : G → ℝ) := v ⬝ᵥ B *ᵥ v

theorem gram_dot (P : Matrix G G ℝ) (v u : G → ℝ) :
    v ⬝ᵥ (Pᵀ*P) *ᵥ u = P *ᵥ v ⬝ᵥ P *ᵥ u := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem gram_form (P : Matrix G G ℝ) (v : G → ℝ) :
    form (Pᵀ*P) v = quad (P *ᵥ v) := gram_dot P v v

def defect (P : Matrix G G ℝ) (v : G → ℝ) := quad v - quad (P *ᵥ v)

variable [DecidableEq G]

def penalty (P : Matrix G G ℝ) (J : ℝ) := op (Pᵀ*P) (J/2)

def control (P : Matrix G G ℝ) (J : ℝ) := resolvent (Pᵀ*P) (J/2)

theorem penalty_eq (P : Matrix G G ℝ) (J : ℝ) (v : G → ℝ) :
    form (penalty P J) v = quad v + (J/2)*defect P v := by
  rw [form,penalty,op_col,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_sub,
    gram_dot]
  rfl

theorem penalty_symm (P : Matrix G G ℝ) (J : ℝ) : (penalty P J).IsSymm := by
  unfold penalty op IsSymm
  rw [transpose_add,transpose_smul,transpose_sub,transpose_one,transpose_mul,
    transpose_transpose]

theorem penalty_upper (P : Matrix G G ℝ) (jp : 0 ≤ J) (v : G → ℝ) :
    form (penalty P J) v ≤ v ⬝ᵥ (v ᵥ* op P J) := by
  rw [penalty_eq,defect,op_row,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_sub,← dotProduct_comm (v ᵥ* P),← dotProduct_mulVec]
  have h := mul_le_mul_of_nonneg_left (twice v (P *ᵥ v)) jp
  unfold quad at *
  linarith

namespace Bi

omit [DecidableEq G] in
theorem defect_nn (r : Bi P) (v : G → ℝ) : 0 ≤ defect P v := sub_nonneg.mpr (r.contract v)

theorem penalty_lower (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    quad v ≤ form (penalty P J) v := by
  rw [penalty_eq]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (r.defect_nn v))

theorem control_bi (r : Bi P) (jp : 0 ≤ J) : Bi (control P J) :=
  (r.transpose.product r).inverse (by positivity)

theorem control_eq (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    penalty P J *ᵥ (control P J *ᵥ v) = v :=
  (r.transpose.product r).solve (by positivity) v

theorem energy_eq (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    form (penalty P J) (control P J *ᵥ v) = form (control P J) v := by
  rw [form,r.control_eq jp,dotProduct_comm,form]

theorem variational (r : Bi P) (jp : 0 ≤ J) (v u : G → ℝ) :
    2*(u ⬝ᵥ v) ≤ form (penalty P J) u + form (control P J) v := by
  let z := control P J *ᵥ v
  have zu : z ⬝ᵥ penalty P J *ᵥ u = u ⬝ᵥ v := by
    rw [(penalty_symm P J).dotProduct_mulVec_comm]
    unfold z
    rw [r.control_eq jp]
  have zz : penalty P J *ᵥ z = v := r.control_eq jp v
  have h := (quad_nn _).trans (r.penalty_lower jp (u-z))
  rw [form,mulVec_sub,zz,sub_dotProduct,dotProduct_sub,dotProduct_sub,zu,
    dotProduct_comm z v] at h
  unfold z at h
  unfold form
  linarith

theorem comparison (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    quad (v ᵥ* resolvent P J) ≤ form (control P J) v := by
  let z := v ᵥ* resolvent P J
  have lower := r.penalty_lower jp z
  have upper := penalty_upper P jp z
  rw [show z ᵥ* op P J = v from r.solve_row jp v] at upper
  have le := r.variational jp v z
  change quad z ≤ _
  linarith only [lower,upper,le]

theorem clipped (r : Bi P) (jp : 0 ≤ J) (un : ∀ i, 0 ≤ u i)
    (le : ∀ i, u i ≤ v i) : quad (u ᵥ* resolvent P J) ≤ form (control P J) v := by
  have s := (r.inverse jp).transpose
  refine le_trans ?_ (r.comparison jp v)
  rw [← mulVec_transpose,← mulVec_transpose,quad_sum,quad_sum]
  apply sum_le_sum
  intro i _
  have low := s.mono (v:=0) un i
  rw [mulVec_zero,Pi.zero_apply] at low
  exact pow_le_pow_left₀ low (s.mono le i) _

end Bi
end ModularGame.Smooth
