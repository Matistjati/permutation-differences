import ModularGame.Comparison
import ModularGame.Kernels

/-!
# Transitions through arbitrary permutations

Row distributions advance by adding a label after undoing the
permutation. On columns, the corresponding action is averaging
forward translates of a test function.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G]
  {μ v u : G → ℝ} {σ : Equiv.Perm G} {s : ℕ} {J : ℝ}

def jump (μ : G → ℝ) := Matrix.of (fun i j => μ (j-i))

def step (μ : G → ℝ) (σ : Equiv.Perm G) := Matrix.of (fun i j => μ (j-σ.symm i))

def translate (b : G) (v : G → ℝ) := fun i => v (i+b)

theorem quad_translate (b : G) (v : G → ℝ) : quad (translate b v) = quad v := by
  rw [quad_sum,quad_sum]
  exact Equiv.sum_comp (Equiv.addRight b) (fun i => (v i)^2)

theorem forward (μ v : G → ℝ) (i : G) :
    (jump μ *ᵥ v) i = ∑ g, μ g * translate g v i := by
  change ∑ j, μ (j-i) * v j = _
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => μ (j-i)*v j)]
  simp [translate]

theorem backward (μ v : G → ℝ) (i : G) :
    (v ᵥ* jump μ) i = Flow.smooth v μ i := by
  change ∑ j, v j * μ (i-j) = _
  rw [← (Equiv.subLeft i).sum_comp (fun j => v j * μ (i-j))]
  simp [Flow.smooth,mul_comm]

theorem dot_jump (μ v u : G → ℝ) :
    (u ᵥ* jump μ) ⬝ᵥ v = ∑ g, μ g * (u ⬝ᵥ translate g v) := by
  rw [← dotProduct_mulVec]
  simp only [dotProduct,forward,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem jump_bi (q : Flow.Kernel s μ) : Bi (jump μ) := by
  refine ⟨fun _ _ => q.nn _,?_,?_⟩
  · funext i
    rw [forward]
    simp [translate,q.mass]
  · funext i
    rw [backward]
    simp [Flow.smooth,q.mass]

theorem step_bi (q : Flow.Kernel s μ) (σ : Equiv.Perm G) : Bi (step μ σ) := by
  refine ⟨fun _ _ => q.nn _,?_,?_⟩
  · funext i
    exact congrFun (jump_bi q).rows (σ.symm i)
  · funext i
    rw [vecMul_apply,one_dotProduct]
    exact (σ.symm.sum_comp (fun j => μ (i-j))).trans ((jump_bi q).col i)

theorem gram_fixed (μ : G → ℝ) (σ : Equiv.Perm G) :
    (step μ σ)ᵀ * step μ σ = (jump μ)ᵀ * jump μ := by
  ext i j
  rw [mul_apply,mul_apply]
  exact σ.symm.sum_comp (fun k => μ (i-k) * μ (j-k))

theorem defect_expand (q : Flow.Kernel s μ) (v : G → ℝ) :
    defect (jump μ) v = ∑ g, μ g * quad (translate g v - jump μ *ᵥ v) := by
  let z := jump μ *ᵥ v
  have eq (g : G) : quad (translate g v - z) =
      quad v - 2 * (z ⬝ᵥ translate g v) + quad z := by
    have h := quad_translate g v
    unfold quad at *
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (translate g v) z,h]
    ring
  have dot : ∑ g, μ g * (z ⬝ᵥ translate g v) = quad z := by
    rw [← dot_jump,← dotProduct_mulVec]
    rfl
  change quad v - quad z = ∑ g, μ g * quad (translate g v - z)
  simp only [eq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    show ∀ g, μ g * (2 * (z ⬝ᵥ translate g v)) = 2 * (μ g * (z ⬝ᵥ translate g v))
      by intro g; ring]
  rw [← sum_mul,← sum_mul,q.mass,← mul_sum,dot]
  ring

variable [DecidableEq G]

theorem comparison_fixed (q : Flow.Kernel s μ) (jp : 0 ≤ J) (σ : Equiv.Perm G)
    (un : ∀ i, 0 ≤ u i) (le : ∀ i, u i ≤ v i) :
    quad (u ᵥ* resolvent (step μ σ) J) ≤ form (control (jump μ) J) v := by
  have h := (step_bi q σ).clipped jp un le
  rwa [control,gram_fixed] at h

theorem comparison_append (q : Flow.Kernel s μ) (jp : 0 ≤ J) (σ : Equiv.Perm G)
    (un : ∀ i, 0 ≤ u i) (le : ∀ i, u i ≤ v i) {Z : Matrix G G ℝ} (z : Bi Z) :
    quad ((u ᵥ* resolvent (step μ σ) J) ᵥ* Z) ≤ form (control (jump μ) J) v :=
  (z.contract_row _).trans (comparison_fixed q jp σ un le)

end ModularGame.Smooth
