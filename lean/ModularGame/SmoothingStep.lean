import ModularGame.Translation

/-!
# A single smoothing step

The test charge is split between a freely chosen positive constant
and an error proportional to the squared translation cost.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] {u v : G → ℝ} {e B : ℝ} {s k : ℕ}

structure Subprob (u : G → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  mass : ∑ i, u i ≤ 1

theorem Subprob.advance (h : Subprob u) {P : Matrix G G ℝ} (m : Bi P) :
    Subprob (u ᵥ* P) := by
  rw [← mulVec_transpose]
  exact ⟨fun i => sum_nonneg fun j _ => mul_nonneg (m.nn j i) (h.nn j),
    by rw [m.transpose.mass]; exact h.mass⟩

theorem Subprob.small (h : Subprob u) (peak : ∀ i, s * u i ≤ 1) :
    s * quad u ≤ 1 := by
  rw [quad_sum,mul_sum]
  apply le_trans _ h.mass
  apply sum_le_sum
  intro i _
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left (h.nn i) (peak i)

theorem charge (ep : 0 < e) (h : quad (v-u) ≤ B) (w : G → ℝ) :
    2*(w ⬝ᵥ u) ≤ 2*(w ⬝ᵥ v) + e + quad w * B / e := by
  have sq := (cauchy w (v-u)).trans (mul_le_mul_of_nonneg_left h (quad_nn _))
  rw [dotProduct_sub] at sq
  rw [← sub_le_iff_le_add',le_div_iff₀ ep]
  nlinarith only [sq,sq_nonneg (w ⬝ᵥ v - w ⬝ᵥ u + e)]

variable [AddCommGroup G] {D : Finset G} {φ ρ : G → ℝ} {C : ℝ}

theorem Subprob.smoothed (h : Subprob u) (q : Flow.Kernel s ρ) :
    s * quad (u ᵥ* jump ρ) ≤ 1 := by
  refine (h.advance (jump_bi q)).small ?_
  intro i
  change (s:ℝ) * (∑ j, u j * ρ (i-j)) ≤ 1
  rw [mul_sum]
  apply le_trans _ h.mass
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (h.nn j) (q.bound _)

theorem Cluster.smooth (a : Cluster D φ C) (cp : 0 ≤ C) (ep : 0 < e)
    (q : Flow.Kernel s ρ) (supp : ∀ v, ρ v ≠ 0 → Flow.Ball D k v) (u : G → ℝ) :
    2*(u ⬝ᵥ φ) ≤ 2*((u ᵥ* jump ρ) ⬝ᵥ φ) + e + quad u * (k^2*(4*C)) / e := by
  let c := quad u * ((k:ℝ)^2*(4*C)) / e
  have line (g : G) (_ : g ∈ univ) :
      ρ g * (2*(u ⬝ᵥ φ)) ≤ 2*(ρ g * (u ⬝ᵥ translate g φ)) + ρ g * (e+c) := by
    by_cases zero : ρ g = 0
    · simp [zero]
    have h := mul_le_mul_of_nonneg_left (charge ep (a.ball cp (supp g zero)) u) (q.nn g)
    change _ ≤ ρ g * (_+e+c) at h
    linarith only [h]
  have h := sum_le_sum line
  rw [← sum_mul,sum_add_distrib,← sum_mul,← mul_sum,q.mass,one_mul,one_mul,← dot_jump] at h
  rwa [← add_assoc] at h

end ModularGame.Smooth
