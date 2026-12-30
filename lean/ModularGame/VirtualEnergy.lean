import ModularGame.WeightedShifts

/-!
# Averaging over a reflected set of unused destinations

The transition matrix can depend on the entire current assignment.
It is fixed before sampling the reflection. The column bound controls
the constant term, and the row bound controls the Fourier remainder.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {R : Finset G} {A : Matrix G G ℝ} {a B η : ℝ}

def started (R : Finset G) (A : Matrix G G ℝ) (h : G) :=
  (fun t => Mixing.mask R (h-t)) ᵥ* A

theorem starts_eq (R : Finset G) (A : Matrix G G ℝ) (h j : G) :
    started R A h j = shifts R (A.col j) h := by
  change ∑ t, Mixing.mask R (h-t)*A t j = ∑ t, A t j * Mixing.mask R (h-t)
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem virtual_energy (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B)
    (nn : ∀ i j, 0 ≤ A i j) (mass : ∀ j, ∑ i, A i j ≤ a)
    (row : ∀ i, quad (A.row i) ≤ η) :
    (∑ h, quad (started R A h))/(Fintype.card G:ℝ) ≤
      R.card^2/(Fintype.card G:ℝ)*a^2 + B*η := by
  have line (j : G) (_ : j ∈ univ) :
      ∑ h, (started R A h j)^2 ≤ R.card^2/(Fintype.card G:ℝ)*a^2 + B*quad (A.col j) := by
    simp only [starts_eq]
    rw [← quad_sum]
    apply (weighted flat bp _).trans
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg (fun i _ => nn i j)) (mass j) 2) (by positivity)
  have both : ∑ j, quad (A.col j) = ∑ i, quad (A.row i) := by
    simp only [quad_sum,col_apply,row_apply]
    rw [sum_comm]
  have h := sum_le_sum line
  rw [sum_comm,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,both] at h
  have lim := sum_le_card_nsmul univ (fun i => quad (A.row i)) η (fun i _ => row i)
  rw [nsmul_eq_mul,card_univ] at lim
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  simp only [quad_sum]
  have upper := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left lim bp))
  exact upper.trans_eq (by ring)

omit [Fintype G] [DecidableEq G] in
def pathMap (σ : Equiv.Perm G) (labels : List G) : Equiv.Perm G :=
  labels.foldl (fun f g => (f.trans σ.symm).trans (Equiv.addRight g)) (Equiv.refl G)

omit [Fintype G] [DecidableEq G] in
theorem pathMap_snoc (σ : Equiv.Perm G) (labels : List G) (g v : G) :
    pathMap σ (labels ++ [g]) v = σ.symm (pathMap σ labels v) + g := by
  rw [pathMap,List.foldl_append]
  rfl

omit [DecidableEq G] in
theorem uniform_position (σ : Equiv.Perm G) (labels : List G) (z : G) (f : G → ℝ) :
    ∑ h, f (pathMap σ labels (h-z)) = ∑ i, f i :=
  Equiv.sum_comp ((Equiv.subRight z).trans (pathMap σ labels)) f

end ModularGame.Smooth
