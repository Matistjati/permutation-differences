import ModularGame.Long.Sample
import ModularGame.Long.Budget

/-!
# Quadratic tests for the terminal supply of independent walks
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long
open Samples Smooth Flow

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {R : Finset G} {μ : G → ℝ} {s k j d : ℕ} {B η : ℝ}

def weight (σ : Equiv.Perm G) (x : α → G) (j : ℕ) (μ : G → ℝ)
    (t : G) (z : Packet α j) (w : G) :=
  μ (w-endpoint σ x t j z)

theorem weighted (σ : Equiv.Perm G) (x : α → G) (j : ℕ) (μ : G → ℝ) :
    matrix (weight σ x j μ) = short (law x) σ j * jump μ := by
  ext t w
  change avg (fun z => μ (w-endpoint σ x t j z)) = _
  rw [map_average (endpoint σ x t j) (fun v => μ (w-v)),Matrix.mul_apply]
  exact sum_congr rfl fun v _ => by rw [walk_law]; rfl

omit [Fintype α] [Nonempty α] in
theorem evaluate (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G)
    (x : α → G) (h : G) (z : Draws α R Q j) (μ : G → ℝ) :
    applyKernel (counts (walks R Q j σ x h) z) μ =
      weights (sample R Q (weight σ x j μ) h) z := by
  funext w
  simp only [applyKernel,counts,sum_mul]
  rw [sum_comm]
  unfold weights
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (walks R Q j σ x h i (z i))]
  · simp [hit,sample,weight,walks]
  · intro y _ ne
    rw [hit,ite_eq_right ne.symm,zero_mul]
  simp

omit [DecidableEq G] [AddCommGroup G] in
theorem kernel_high (k : Kernel s μ) (v : G) : μ v ≤ 1 :=
  (single_le_sum (f:=μ) (fun w _ => k.nn w) (mem_univ v)).trans_eq k.mass

omit [DecidableEq G] in
theorem composite_rows {A : Matrix G G ℝ} (a : Bi A) (k : Kernel s μ) (t : G) :
    s * quad ((A * jump μ).row t) ≤ 1 := by
  have bi := a.product (jump_bi k)
  have sub : Subprob ((A * jump μ).row t) := ⟨bi.nn t,(bi.row t).le⟩
  apply sub.small
  intro w
  rw [Matrix.row_apply,Matrix.mul_apply,mul_sum]
  apply le_trans _ (a.row t).le
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (a.nn t v) (k.bound _)

theorem smoothed (x : α → G) (σ : Equiv.Perm G)
    (base : ∀ t, quad ((short (law x) σ j).row t) * d ≤ η)
    (dp : 0 < d) (ep : 1 ≤ η) (test : (s=d ∧ μ=point) ∨ Kernel s μ)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B) (Q : ℕ) :
    avg (fun h => avg (fun z =>
      energy (applyKernel (counts (walks R Q j σ x h) z) μ))) ≤
      Q^2 * (R.card^2/(Fintype.card G:ℝ) + B*(η/s)) + R.card * Q := by
  obtain ⟨k,ker⟩ : ∃ k, Kernel k μ := by
    rcases test with h|h
    · exact ⟨1,by rw [h.2]; exact point_kernel⟩
    exact ⟨_,h⟩
  have bi := short_bi (law_kernel x) σ j
  have matrixBi : Bi (matrix (weight σ x j μ)) := by
    rw [weighted]
    exact bi.product (jump_bi ker)
  have bound (t : G) : quad ((matrix (weight σ x j μ)).row t) ≤ η/s := by
    rw [weighted]
    rcases test with ⟨rfl,_⟩|tst
    · rw [le_div_iff₀ (Nat.cast_pos.mpr dp),row_mul_eq_vecMul_row]
      exact (mul_le_mul_of_nonneg_right ((jump_bi ker).contract_row _)
        (Nat.cast_nonneg _)).trans (base t)
    rw [le_div_iff₀ (Nat.cast_pos.mpr tst.pos),mul_comm]
    exact (composite_rows bi tst t).trans ep
  have mass (t : G) (z : Packet α j) : ∑ w, weight σ x j μ t z w ≤ 1 :=
    ((Equiv.subRight (endpoint σ x t j z)).sum_comp μ).le.trans_eq ker.mass
  have hh := reflected (weight σ x j μ) (fun _ _ _ => ker.nn _)
    (fun _ _ _ => kernel_high ker _) mass (fun w => (matrixBi.col w).le)
    bound flat bp Q
  simpa only [one_pow,mul_one,evaluate] using hh

end ModularGame.Long
