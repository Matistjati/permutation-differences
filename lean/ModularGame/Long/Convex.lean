import ModularGame.Long.Sample

/-!
# Mixing rows and mixing disjoint rows
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {α G : Type*} [Fintype α] [Nonempty α] [Fintype G] {K : ℝ}

theorem sq_avg (f : α → ℝ) : (avg f)^2 ≤ avg (fun a => (f a)^2) := by
  have pos : 0 < (Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have le := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at le
  unfold avg
  rw [div_pow,div_le_div_iff₀ (by positivity) pos]
  linarith only [mul_le_mul_of_nonneg_left le pos.le]

theorem convex (f : α → G → ℝ) (row : ∀ a, quad (f a) ≤ K) :
    quad (fun w => avg (fun a => f a w)) ≤ K := by
  rw [quad_sum]
  apply (sum_le_sum (s:=univ) (fun w _ => sq_avg (fun a => f a w))).trans
  rw [← Samples.total (fun a w => (f a w)^2)]
  simpa only [quad_sum] using (mono row).trans_eq (constant K)

omit [Nonempty α] in
theorem exclusive (f : α → ℝ) (apart : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i, f i)^2 = ∑ i, (f i)^2 := by
  classical
  by_cases some : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := some
    have low (j : α) (_ : j ∈ univ) (ne : j ≠ i) : f j = 0 := by
      exact of_not_not fun h => ne (apart j i h hi)
    rw [sum_eq_single i low (by simp),sum_eq_single i]
    · intro j hj ne
      simp [low j hj ne]
    simp
  push Not at some
  simp [some]

theorem disjoint_avg (f : α → G → ℝ)
    (apart : ∀ w i j, f i w ≠ 0 → f j w ≠ 0 → i = j)
    (row : ∀ a, quad (f a) ≤ K) :
    quad (fun w => avg (fun a => f a w)) ≤ K / Fintype.card α := by
  have pos : 0 < (Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [quad_sum]
  simp only [avg,div_pow,exclusive (fun a => f a _) (apart _),← sum_div]
  rw [sum_comm]
  have high := sum_le_sum (s:=univ) (fun a _ => row a)
  simp only [quad_sum,sum_const,card_univ,nsmul_eq_mul] at high
  rw [div_le_div_iff₀ (by positivity) pos]
  linarith only [mul_le_mul_of_nonneg_left high pos.le]

end ModularGame.Long
