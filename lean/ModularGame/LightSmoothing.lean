import ModularGame.WeightedFourier
import ModularGame.SmoothingStep
import ModularGame.LightComparison

/-!
# Smoothing with a spectrally close reference distribution

When the step distribution is close in Fourier norm to a distribution
with small atoms, the one-step contraction estimate suffices.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] {a b J : ℝ} {μ ρ u v : G → ℝ} {s H : ℕ}

theorem quad_add (u v : G → ℝ) : quad (u+v) ≤ 2*quad u + 2*quad v := by
  have h := twice u v
  unfold quad at *
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]
  linarith

variable [AddCommGroup G]

def Close (μ ρ : G → ℝ) (a : ℝ) :=
  ∀ χ, ‖transform μ χ - transform ρ χ‖^2 ≤ a

theorem transform_sub (μ ρ : G → ℝ) (χ : AddChar G ℂ) :
    transform (μ-ρ) χ = transform μ χ - transform ρ χ := by
  simp only [transform,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem Subprob.test (sub : Subprob u) (ref : Flow.Kernel H ρ) :
    quad (jump ρ *ᵥ u) ≤ 1/(H:ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr ref.pos),mul_comm]
  have h := sub.advance (jump_bi ref).transpose
  rw [vecMul_transpose] at h
  apply h.small
  intro i
  change (H:ℝ)*(∑ j, ρ (j-i) * u j) ≤ 1
  rw [mul_sum]
  apply le_trans _ sub.mass
  apply sum_le_sum
  intro j _
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sub.nn _) (ref.bound _)

variable [DecidableEq G]

theorem near (sub : Subprob u) (ref : Flow.Kernel H ρ) (close : Close μ ρ a) :
    quad (jump μ *ᵥ u) ≤ 2*a*quad u + 2/H := by
  have eq : jump μ = jump (μ-ρ) + jump ρ := by
    ext i j
    simp [jump]
  have h := contract_fourier (μ:=μ-ρ) (a:=a) (fun χ => by
    rw [transform_sub]; exact close χ) u
  rw [eq,add_mulVec]
  apply (quad_add _ _).trans
  rw [show (2:ℝ)/H = 2*(1/H) by ring]
  linarith only [h,sub.test ref]

theorem light (q : Flow.Kernel s μ) (ref : Flow.Kernel H ρ)
    (close : Close μ ρ a) (ap : 0 ≤ a) (jp : 0 < J)
    (sub : Subprob u) (low : quad u ≤ b) :
    form (control (jump μ) J) u ≤ (2/J + 2*a)*b + 2/H := by
  have h := mul_le_mul_of_nonneg_left low (show 0 ≤ 2/J + 2*a by positivity)
  linarith only [(jump_bi q).light jp u,near sub ref close,h]

end ModularGame.Smooth
