import ModularGame.VirtualEnergy
import ModularGame.LightSmoothing
import ModularGame.Geometric

/-!
# Mixing for step distributions with few large Fourier coefficients

A row is permuted, then convolved with μ. Parseval gives contraction
by at least a factor of two, up to one unit of squared Fourier mass
for each exceptional character.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G]
  {μ ρ v : G → ℝ} {σ : Equiv.Perm G} {s H : ℕ}

theorem Subprob.coefficient (h : Subprob v) (χ : AddChar G ℂ) :
    ‖transform v χ‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ h.mass)
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nn i),χ.norm_apply,mul_one]

theorem undo (σ : Equiv.Perm G) (v μ : G → ℝ) :
    v ᵥ* step μ σ = (fun i => v (σ i)) ᵥ* jump μ := by
  funext j
  change ∑ i, v i * μ (j - σ.symm i) = ∑ i, v (σ i) * μ (j-i)
  rw [← Equiv.sum_comp σ (fun i => v i * μ (j - σ.symm i))]
  simp

omit [AddCommGroup G] in
theorem Subprob.permute (h : Subprob v) (σ : Equiv.Perm G) :
    Subprob (fun i => v (σ i)) :=
  ⟨fun _ => h.nn _,(Equiv.sum_comp σ v).le.trans h.mass⟩

variable [DecidableEq G] {E : Finset (AddChar G ℂ)}

def Exceptions (μ : G → ℝ) (E : Finset (AddChar G ℂ)) :=
  ∀ χ ∉ E, ‖transform μ χ‖ ≤ 2/3

theorem Exceptions.jump_bound (q : Flow.Kernel s μ) (few : Exceptions μ E)
    (h : Subprob v) :
    Fintype.card G * quad (v ᵥ* jump μ) ≤
      (Fintype.card G:ℝ) * quad v / 2 + E.card := by
  classical
  have sub := h.advance (jump_bi q)
  have line (χ : AddChar G ℂ) (_ : χ ∈ univ) :
      ‖transform (v ᵥ* jump μ) χ‖^2 ≤
        ‖transform v χ‖^2 / 2 + (if χ ∈ E then 1 else 0 : ℝ) := by
    split
    · have hsq := pow_le_pow_left₀ (norm_nonneg _) (sub.coefficient χ) 2
      linarith only [hsq,sq_nonneg ‖transform v χ‖]
    · rename_i out
      rw [transform_backward,norm_mul,mul_pow,add_zero]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (few χ out) 2
      have le : ‖transform μ χ‖^2 ≤ 1/2 := by linarith only [hsq]
      linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg ‖transform v χ‖)]
  have total := sum_le_sum line
  rw [parseval,sum_add_distrib,← sum_div,parseval,← sum_filter,
    show univ.filter (fun χ => χ ∈ E) = E by ext; simp,sum_const,nsmul_eq_mul,mul_one] at total
  exact total

theorem Exceptions.advance (q : Flow.Kernel s μ) (few : Exceptions μ E)
    (σ : Equiv.Perm G) (h : Subprob v) :
    Fintype.card G * quad (v ᵥ* step μ σ) ≤
      (Fintype.card G:ℝ) * quad v / 2 + E.card := by
  have eq : quad (fun i => v (σ i)) = quad v := by
    rw [quad_sum,quad_sum]
    exact Equiv.sum_comp σ (fun i => (v i)^2)
  rw [undo,←eq]
  exact few.jump_bound q (h.permute σ)

theorem Exceptions.iterate (q : Flow.Kernel s μ) (few : Exceptions μ E)
    (σ : Equiv.Perm G) (h : Subprob v) (j : ℕ) :
    Fintype.card G * quad (v ᵥ* (step μ σ)^j) ≤
      (Fintype.card G:ℝ) * quad v / 2^j + 2*E.card := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,vecMul_one,div_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    rw [pow_succ,← vecMul_vecMul,pow_succ,← div_div]
    linarith only [ih,few.advance q σ (h.advance ((step_bi q σ).power j))]

theorem reference_exceptions (ref : Flow.Kernel H ρ) (close : Close μ ρ (1/9)) :
    ∃ E, Exceptions μ E ∧ E.card * H ≤ 9 * Fintype.card G := by
  classical
  let E := univ.filter (fun χ => 1/3 < ‖transform ρ χ‖)
  refine ⟨E,?_,?_⟩
  · intro χ out
    have low : ‖transform ρ χ‖ ≤ 1/3 :=
      le_of_not_gt fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
    have small : ‖transform μ χ - transform ρ χ‖ ≤ 1/3 := by
      nlinarith only [close χ]
    linarith only [norm_le_norm_sub_add (transform μ χ) (transform ρ χ),low,small]
  · have line (χ : AddChar G ℂ) (hχ : χ ∈ E) :
        (1:ℝ) ≤ 9*‖transform ρ χ‖^2 := by
      nlinarith only [(mem_filter.mp hχ).2]
    have bound := sum_le_sum line
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at bound
    have all : (E.card:ℝ) ≤ 9 * (Fintype.card G * quad ρ) := by
      rw [← parseval]
      exact bound.trans (mul_le_mul_of_nonneg_left
        (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) (by norm_num))
    have kernel : Subprob ρ := ⟨ref.nn,ref.mass.le⟩
    have a := kernel.small ref.bound
    have le : (E.card:ℝ)*H ≤ 9*Fintype.card G := by
      linarith only [mul_le_mul_of_nonneg_right all (Nat.cast_nonneg H),
        mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (Fintype.card G))]
    exact_mod_cast le

end ModularGame.Smooth
