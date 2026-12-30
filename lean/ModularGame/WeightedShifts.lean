import ModularGame.WeightedFourier

/-!
# Weighted eligible-shift counts

For each shift sum the endpoint weights whose partners belong to H.
The trivial character sees their total mass. A squared Fourier cap
on all other characters bounds the remaining contribution.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G] {μ v : G → ℝ} {a : ℝ}

theorem transform_backward (μ v : G → ℝ) (χ : AddChar G ℂ) :
    transform (v ᵥ* jump μ) χ = transform v χ * transform μ χ := by
  have line (i : G) : ∑ h, ((v i:ℂ)*μ (h-i))*χ h =
      ((v i:ℂ)*χ i) * transform μ χ := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun h => ((v i:ℂ)*μ (h-i))*χ h)]
    simp only [Equiv.coe_addLeft,add_sub_cancel_left,transform,mul_sum,χ.map_add_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [transform,vecMul_apply,dotProduct,col_apply,jump,of_apply,
    Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => line i

theorem transform_zero (v : G → ℝ) : transform v 0 = ((∑ i, v i : ℝ):ℂ) := by
  simp [transform]

variable [DecidableEq G] {H : Finset G}

def shifts (H : Finset G) (v : G → ℝ) := v ᵥ* jump (Mixing.mask H)

theorem shifts_eq (H : Finset G) (v : G → ℝ) (h : G) :
    shifts H v h = ∑ i, if h-i ∈ H then v i else 0 := by
  change ∑ i, v i * Mixing.mask H (h-i) = _
  simp [Mixing.mask]

theorem transform_mask (H : Finset G) (χ : AddChar G ℂ) :
    transform (Mixing.mask H) χ = Endpoints.spectrum H χ := by
  simp [transform,Mixing.mask,Endpoints.spectrum,apply_ite Complex.ofReal]

theorem weighted (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum H χ‖^2 ≤ a)
    (an : 0 ≤ a) (v : G → ℝ) :
    quad (shifts H v) ≤ H.card^2/(Fintype.card G:ℝ) * (∑ i, v i)^2 + a*quad v := by
  classical
  have line (χ : AddChar G ℂ) :
      ‖transform (shifts H v) χ‖^2 = ‖transform v χ‖^2 * ‖Endpoints.spectrum H χ‖^2 := by
    rw [shifts,transform_backward,transform_mask,norm_mul,mul_pow]
  have low : ∑ χ ∈ univ.erase (0 : AddChar G ℂ), ‖transform (shifts H v) χ‖^2 ≤
      a * Fintype.card G * quad v := by
    have le (χ : AddChar G ℂ) (h : χ ∈ univ.erase 0) :
        ‖transform (shifts H v) χ‖^2 ≤ a * ‖transform v χ‖^2 := by
      rw [line,mul_comm]
      exact mul_le_mul_of_nonneg_right (flat χ (mem_erase.mp h).1) (sq_nonneg _)
    apply (sum_le_sum le).trans
    rw [← mul_sum,mul_assoc,← parseval]
    exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) an
  have np : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ np
  rw [← parseval,← sum_erase_add univ _ (mem_univ (0 : AddChar G ℂ)),line,
    transform_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs,Endpoints.main_term,
    mul_add,← mul_assoc,mul_div_cancel₀ _ np.ne']
  linarith only [low]

end ModularGame.Smooth
