import ModularGame.Transition

/-!
# Cross terms before the later collection

A doubly stochastic matrix preserves the total mass of the earlier
rows. Conditional first moments of the next row suffice to bound
both cross terms, including for a nonsymmetric matrix.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G α : Type*} [Fintype G] {K : Matrix G G ℝ} {D : Finset α}
  {v : G → ℝ} {u : α → G → ℝ} {k a b : ℝ}

theorem Bi.positive (r : Bi K) (nv : ∀ i, 0 ≤ v i) (i : G) : 0 ≤ (K *ᵥ v) i :=
  sum_nonneg fun j _ => mul_nonneg (r.nn i j) (nv j)

theorem Bi.form_nn (r : Bi K) (nv : ∀ i, 0 ≤ v i) : 0 ≤ form K v :=
  sum_nonneg fun i _ => mul_nonneg (nv i) (r.positive nv i)

theorem Bi.cross (r : Bi K) (nv : ∀ i, 0 ≤ v i) (mass : ∑ i, v i ≤ k)
    (ap : 0 ≤ a) (mean : ∀ i, ∑ p ∈ D, u p i ≤ D.card * a) :
    ∑ p ∈ D, (u p ⬝ᵥ K *ᵥ v) ≤ D.card * a * k := by
  unfold dotProduct
  rw [sum_comm]
  have line (i : G) (_ : i ∈ univ) :
      ∑ p ∈ D, u p i * (K *ᵥ v) i ≤ D.card * a * (K *ᵥ v) i := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (mean i) (r.positive nv _)
  have h := sum_le_sum line
  rw [← mul_sum,r.mass] at h
  exact h.trans (mul_le_mul_of_nonneg_left mass (by positivity))

theorem form_add (K : Matrix G G ℝ) (v u : G → ℝ) :
    form K (v+u) = form K v + u ⬝ᵥ Kᵀ *ᵥ v + u ⬝ᵥ K *ᵥ v + form K u := by
  rw [form,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    mulVec_transpose,dotProduct_comm u (v ᵥ* K),← dotProduct_mulVec]
  unfold form
  ring

theorem Bi.increment (r : Bi K) (nv : ∀ i, 0 ≤ v i) (mass : ∑ i, v i ≤ k)
    (ap : 0 ≤ a) (mean : ∀ i, ∑ p ∈ D, u p i ≤ D.card * a)
    (bound : ∀ p ∈ D, form K (u p) ≤ b) :
    ∑ p ∈ D, form K (v + u p) ≤ D.card * (form K v + b + 2*k*a) := by
  have one := r.cross nv mass ap mean
  have two := r.transpose.cross nv mass ap mean
  have within := sum_le_card_nsmul _ _ _ bound
  rw [nsmul_eq_mul] at within
  simp only [form_add,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [one,two,within]

end ModularGame.Smooth
