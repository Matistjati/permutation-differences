import ModularGame.Comparison

/-!
# A one-step estimate on the comparison form

Move the transition operator through its comparison resolvent.
The new resolvent is again doubly stochastic, giving a contraction
proof without diagonalizing the Gram matrix.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth.Bi

variable {G : Type*} [Fintype G] [DecidableEq G] {P : Matrix G G ℝ} {J : ℝ}

theorem intertwine (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    P *ᵥ (control P J *ᵥ v) =
      resolvent (P * Pᵀ) (J/2) *ᵥ (P *ᵥ v) := by
  let z := control P J *ᵥ v
  have eq : op (P * Pᵀ) (J/2) *ᵥ (P *ᵥ z) = P *ᵥ v := by
    calc
      _ = P *ᵥ (penalty P J *ᵥ z) := by
        rw [penalty,op_col,op_col,mulVec_add,mulVec_smul,mulVec_sub,
          ← mulVec_mulVec,← mulVec_mulVec]
      _ = _ := by rw [show penalty P J *ᵥ z = v from r.control_eq jp v]
  have s := r.product r.transpose
  exact (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (s.invertible (by positivity : 0 ≤ J/2)))) (eq.trans (s.solve (by positivity) _).symm)

theorem one_step (r : Bi P) (jp : 0 ≤ J) (v : G → ℝ) :
    (1+J/2) * form (control P J) v ≤ quad v + (J/2)*quad (P *ᵥ v) := by
  have eq := congrArg (fun z => v ⬝ᵥ z) (r.control_eq jp v)
  rw [penalty,op_col,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_sub,
    gram_dot,r.intertwine jp] at eq
  have s := (r.product r.transpose).inverse (by positivity : 0 ≤ J/2)
  have bound : (P *ᵥ v) ⬝ᵥ (resolvent (P * Pᵀ) (J/2) *ᵥ (P *ᵥ v)) ≤
      quad (P *ᵥ v) := by
    linarith only [twice (P *ᵥ v) (resolvent (P * Pᵀ) (J/2) *ᵥ (P *ᵥ v)),
      s.contract (P *ᵥ v)]
  change (1+J/2) * (v ⬝ᵥ control P J *ᵥ v) ≤ (v ⬝ᵥ v) + _
  linarith only [eq,mul_le_mul_of_nonneg_left bound jp]

theorem light (r : Bi P) (jp : 0 < J) (v : G → ℝ) :
    form (control P J) v ≤ 2/J * quad v + quad (P *ᵥ v) := by
  have nn := (quad_nn _).trans ((r.penalty_lower jp.le (control P J *ᵥ v)).trans
    (r.energy_eq jp.le v).le)
  rw [div_mul_eq_mul_div,div_add' _ _ _ jp.ne',le_div_iff₀ jp]
  linarith only [r.one_step jp.le v,nn]

end ModularGame.Smooth.Bi
