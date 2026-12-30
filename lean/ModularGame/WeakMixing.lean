import ModularGame.WalkSpectrum

/-!
# Mixing for near-unit Fourier thresholds

Only the nonexceptional part of the Fourier mass is contracted.
Keeping the factor ε on the exceptional contribution gives a
stationary error independent of the contraction time.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G]
  {μ v : G → ℝ} {σ : Equiv.Perm G} {s j : ℕ} {ε : ℝ} {E : Finset (AddChar G ℂ)}

structure Weak (μ : G → ℝ) (ε : ℝ) (E : Finset (AddChar G ℂ)) : Prop where
  nn : 0 ≤ ε
  le : ε ≤ 1
  bound : ∀ χ ∉ E, ‖transform μ χ‖^2 ≤ 1-ε

variable [DecidableEq G]

theorem Weak.jump (q : Flow.Kernel s μ) (few : Weak μ ε E) (h : Subprob v) :
    Fintype.card G * quad (v ᵥ* Smooth.jump μ) ≤
      (1-ε) * ((Fintype.card G:ℝ) * quad v) + ε*E.card := by
  classical
  have law : Subprob μ := ⟨q.nn,q.mass.le⟩
  have line (χ : AddChar G ℂ) (_ : χ ∈ univ) :
      ‖transform (v ᵥ* Smooth.jump μ) χ‖^2 ≤ (1-ε) * ‖transform v χ‖^2 +
        (if χ ∈ E then ε else 0 : ℝ) := by
    rw [transform_backward,norm_mul,mul_pow]
    split
    · have hμ : ‖transform μ χ‖^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (law.coefficient χ) 2
      have hv : ‖transform v χ‖^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (h.coefficient χ) 2
      linarith only [mul_le_mul_of_nonneg_left hμ (sq_nonneg ‖transform v χ‖),
        mul_le_mul_of_nonneg_left hv few.nn]
    · rename_i out
      rw [add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right (few.bound χ out) (sq_nonneg _)
  have total := sum_le_sum line
  rw [parseval,sum_add_distrib,← mul_sum,parseval,← sum_filter,
    show univ.filter (fun χ => χ ∈ E) = E by ext; simp,sum_const,nsmul_eq_mul,
    mul_comm _ ε] at total
  exact total

theorem Weak.advance (q : Flow.Kernel s μ) (few : Weak μ ε E) (σ : Equiv.Perm G)
    (h : Subprob v) :
    Fintype.card G * quad (v ᵥ* step μ σ) ≤
      (1-ε) * ((Fintype.card G:ℝ) * quad v) + ε*E.card := by
  have eq : quad (fun i => v (σ i)) = quad v := by
    rw [quad_sum,quad_sum]
    exact Equiv.sum_comp σ (fun i => (v i)^2)
  rw [undo,←eq]
  exact few.jump q (h.permute σ)

theorem Weak.iterate (q : Flow.Kernel s μ) (few : Weak μ ε E) (σ : Equiv.Perm G)
    (h : Subprob v) (j : ℕ) :
    Fintype.card G * quad (v ᵥ* (step μ σ)^j) ≤
      (1-ε)^j * ((Fintype.card G:ℝ) * quad v) + E.card := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,vecMul_one,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    rw [pow_succ,← vecMul_vecMul,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr few.le),
      few.advance q σ (h.advance ((step_bi q σ).power j))]

theorem Weak.mix (q : Flow.Kernel s μ) (few : Weak μ ε E) (σ : Equiv.Perm G)
    (h : Subprob v) (time : (Fintype.card G:ℝ) ≤ Real.exp (j*ε)) :
    Fintype.card G * quad (v ᵥ* (step μ σ)^j) ≤ 1 + (E.card:ℝ) := by
  have small : quad v ≤ 1 := by
    have peak (i : G) : v i ≤ 1 :=
      (single_le_sum (f:=v) (fun _ _ => h.nn _) (mem_univ i)).trans h.mass
    simpa using h.small (s:=1) (fun i => by simpa using peak i)
  apply (few.iterate q σ h j).trans
  apply add_le_add_left
  have rate : (1-ε)^j ≤ Real.exp (-(j*ε)) := by
    rw [← mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr few.le)
      (by linarith only [Real.add_one_le_exp (-ε)]) j
  have law := (mul_le_of_le_one_right (Nat.cast_nonneg (Fintype.card G)) small).trans time
  apply (mul_le_mul rate law (mul_nonneg (Nat.cast_nonneg _) (quad_nn _))
    (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

end ModularGame.Smooth
