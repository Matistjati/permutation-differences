import ModularGame.SampleCollision

/-!
# Distinct surviving endpoints

The collision count includes all discarded draws. It is an upper
bound for the corresponding count on any subset chosen afterwards.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Smooth

variable {α G J : Type*} [DecidableEq G] [Fintype G] [Fintype J]

theorem supported (f : J → α → G) (z : J → α) (S : Finset J) :
    (S.card:ℝ)^2 ≤ ((S.image (fun i => f i (z i))).card:ℝ) * quad (counts f z) := by
  let E := S.image (fun i => f i (z i))
  have mass : (S.card:ℝ) ≤ ∑ w ∈ E, counts f z w := by
    unfold counts
    rw [sum_comm]
    have eq (i : J) (hi : i ∈ S) : ∑ w ∈ E, hit (f i (z i)) w = 1 := by
      rw [show (∑ w ∈ E, hit (f i (z i)) w) =
        ∑ w ∈ E, if f i (z i) = w then (1:ℝ) else 0 from rfl,sum_ite_eq]
      exact ite_eq_left_iff.mpr (fun out => (out (mem_image_of_mem _ hi)).elim)
    have all : ∑ i ∈ S, ∑ w ∈ E, hit (f i (z i)) w = S.card := by
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_one]
    rw [← all]
    exact sum_le_univ_sum_of_nonneg fun i => sum_nonneg fun w _ =>
      by unfold hit; split <;> simp
  have sq := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (counts f z)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at sq
  apply ((pow_le_pow_left₀ (Nat.cast_nonneg _) mass 2).trans sq).trans
  rw [quad_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))
    (Nat.cast_nonneg _)

theorem support_bound (f : J → α → G) (z : J → α) (S : Finset J)
    {C N : ℝ} (pos : 0 < N) (many : N ≤ 2*S.card)
    (low : quad (counts f z) ≤ C*N) :
    N ≤ 4*C*((S.image (fun i => f i (z i))).card:ℝ) := by
  apply le_of_mul_le_mul_right _ pos
  have h := (supported f z S).trans (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
  linarith only [h,pow_le_pow_left₀ pos.le many 2]

end ModularGame.Samples
