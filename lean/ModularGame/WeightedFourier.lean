import ModularGame.Transition
import ModularGame.Fourier

/-!
# Weighted finite Fourier estimates

These real-valued versions apply to probability vectors, visit
counts in expectation, and signed differences of two distributions.
-/
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G] {μ v : G → ℝ} {a : ℝ}

def transform (v : G → ℝ) (χ : AddChar G ℂ) := ∑ x, (v x:ℂ)*χ x

theorem square_transform (v : G → ℝ) (χ : AddChar G ℂ) :
    ((‖transform v χ‖^2:ℝ):ℂ) =
      ∑ x, ∑ y, ((v x:ℂ)*v y) * χ (x-y) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,transform,map_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_mul,Complex.conj_ofReal,← Endpoints.cross]
  ring

theorem parseval [DecidableEq G] (v : G → ℝ) :
    ∑ χ, ‖transform v χ‖^2 = (Fintype.card G:ℝ)*quad v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,quad_sum,
    Complex.ofReal_sum,mul_sum]
  simp only [square_transform]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,ite_true,Complex.ofReal_pow]
  ring

theorem shifted (v : G → ℝ) (g : G) (χ : AddChar G ℂ) :
    transform (translate g v) χ = conj (χ g) * transform v χ := by
  unfold transform
  rw [mul_sum,← (Equiv.subRight g).sum_comp (fun i => (translate g v i:ℂ) * χ i)]
  apply sum_congr rfl
  intro i _
  change (v (i-g+g):ℂ)*χ (i-g) = _
  rw [sub_add_cancel,← Endpoints.cross]
  ring

theorem transform_jump (μ v : G → ℝ) (χ : AddChar G ℂ) :
    transform (jump μ *ᵥ v) χ = conj (transform μ χ)*transform v χ := by
  have eq (g : G) :
      ∑ i, ((μ g:ℂ)*translate g v i) * χ i =
      conj ((μ g:ℂ)*χ g) * transform v χ := by
    rw [map_mul,Complex.conj_ofReal,mul_assoc,← shifted]
    unfold transform
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [transform,forward,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,map_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun g _ => eq g)

theorem contract_fourier [DecidableEq G] (flat : ∀ χ, ‖transform μ χ‖^2 ≤ a)
    (v : G → ℝ) : quad (jump μ *ᵥ v) ≤ a * quad v := by
  apply le_of_mul_le_mul_left _
    (show (0:ℝ) < Fintype.card G from Nat.cast_pos.mpr Fintype.card_pos)
  rw [← parseval,mul_left_comm,← parseval,mul_sum]
  apply sum_le_sum
  intro χ _
  rw [transform_jump,norm_mul,Complex.norm_conj,mul_pow]
  exact mul_le_mul_of_nonneg_right (flat χ) (sq_nonneg _)

end ModularGame.Smooth
