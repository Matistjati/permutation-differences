import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubly stochastic matrices on a finite state space

Distributions act as row vectors and tests as column vectors. Every
doubly stochastic matrix is a contraction in squared Euclidean norm.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] {P Q : Matrix G G ℝ} {v u : G → ℝ}

def quad (v : G → ℝ) := v ⬝ᵥ v

theorem quad_sum (v : G → ℝ) : quad v = ∑ i, (v i)^2 := by simp [quad,dotProduct,sq]

theorem quad_nn (v : G → ℝ) : 0 ≤ quad v := by
  rw [quad_sum]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem twice (v u : G → ℝ) : 2*(v ⬝ᵥ u) ≤ quad v + quad u := by
  have h := quad_nn (v-u)
  rw [quad,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u v] at h
  unfold quad
  linarith

structure Bi (P : Matrix G G ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  rows : P *ᵥ 1 = 1
  cols : 1 ᵥ* P = 1

namespace Bi

theorem row (r : Bi P) (i : G) : ∑ j, P i j = 1 := by
  have h := congrFun r.rows i
  rw [mulVec_apply,dotProduct_one] at h
  exact h

theorem col (r : Bi P) (j : G) : ∑ i, P i j = 1 := by
  have h := congrFun r.cols j
  rw [vecMul_apply,one_dotProduct] at h
  exact h

theorem transpose (r : Bi P) : Bi Pᵀ :=
  ⟨fun i j => r.nn j i, by rw [mulVec_transpose,r.cols], by rw [vecMul_transpose,r.rows]⟩

theorem product (r : Bi P) (s : Bi Q) : Bi (P*Q) := by
  refine ⟨fun i j => ?_,by rw [← mulVec_mulVec,s.rows,r.rows],
    by rw [← vecMul_vecMul,r.cols,s.cols]⟩
  rw [mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg (r.nn i k) (s.nn k j)

theorem mass (r : Bi P) (v : G → ℝ) : ∑ i, (P *ᵥ v) i = ∑ i, v i := by
  rw [← one_dotProduct,dotProduct_mulVec,r.cols,one_dotProduct]

theorem mono (r : Bi P) (le : ∀ i, v i ≤ u i) (i : G) :
    (P *ᵥ v) i ≤ (P *ᵥ u) i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (r.nn i j)

theorem lower (r : Bi P) (v : G → ℝ) (i : G) (h : ∀ j, v i ≤ v j) :
    v i ≤ (P *ᵥ v) i := by
  have a := r.mono (v:=fun _ => v i) h i
  have eq : (P *ᵥ fun _ => v i) i = v i := by
    change ∑ j, P i j * v i = v i
    rw [← sum_mul,r.row,one_mul]
  rwa [eq] at a

theorem contract (r : Bi P) (v : G → ℝ) : quad (P *ᵥ v) ≤ quad v := by
  rw [quad_sum,quad_sum,← r.mass (fun i => (v i)^2)]
  apply sum_le_sum
  intro i _
  let a := (P *ᵥ v) i
  have le : 0 ≤ ∑ j, P i j * (v j ^ 2 - 2*a*v j + a^2) := by
    apply sum_nonneg
    intro j _
    apply mul_nonneg (r.nn i j)
    nlinarith [sq_nonneg (v j-a)]
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    show ∀ j, P i j * (2*a*v j) = 2*a * (P i j*v j) by intro j; ring] at le
  rw [← sum_mul,r.row,one_mul,← mul_sum] at le
  change 0 ≤ (P *ᵥ fun j => v j^2) i - 2*a*a + a^2 at le
  change a^2 ≤ _
  linarith

theorem contract_row (r : Bi P) (v : G → ℝ) : quad (v ᵥ* P) ≤ quad v := by
  rw [← mulVec_transpose]
  exact r.transpose.contract v

end Bi
end ModularGame.Smooth
