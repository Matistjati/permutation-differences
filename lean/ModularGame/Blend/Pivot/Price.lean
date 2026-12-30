import ModularGame.Blend.Pivot.Steps

/-!
# Common denominators throughout a compression level

The input denominator is multiplied once by the determinant of the
current basis, even after several exchanges in the same level.
This applies to every intermediate state.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot

variable {I J : Type*} {Q : ℤ} {y z : ℚ}

def Over (Q : ℤ) (y : ℚ) := ∃ a : ℤ, (Q:ℚ)*y = (a:ℚ)

theorem over_zero (Q : ℤ) : Over Q 0 := ⟨0,by simp⟩
theorem over_one (Q : ℤ) : Over Q 1 := ⟨Q,by simp⟩

theorem Over.sub (u : Over Q y) (v : Over Q z) : Over Q (y-z) := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨i-j,by rw [mul_sub,hi,hj,Int.cast_sub]⟩

theorem Over.int (u : Over Q y) (i : ℤ) : Over Q (y*(i:ℚ)) := by
  obtain ⟨k,hk⟩ := u
  exact ⟨k*i,by rw [← mul_assoc,hk,Int.cast_mul]⟩

theorem Over.mul (u : Over Q y) (D : ℤ) : Over (Q*D) y := by
  obtain ⟨k,hk⟩ := u
  exact ⟨D*k,by rw [Int.cast_mul,Int.cast_mul,mul_comm (Q:ℚ),mul_assoc,hk]⟩

theorem over_sum {U : Finset J} {y : J → ℚ} (whole : ∀ j ∈ U, Over Q (y j)) :
    Over Q (∑ j ∈ U, y j) := by
  classical
  unfold Over at whole
  choose! k hk using whole
  exact ⟨∑ j ∈ U, k j,by rw [mul_sum,Int.cast_sum];exact sum_congr rfl hk⟩

variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  {P : Matrix I J ℤ} {b : I → J} {x h u : J → ℚ} {S : Finset J}
  (q : State P h u S b x) (width : ∀ j, h j = 0 ∨ h j = 1) (given : ∀ j, Over Q (u j))
include q width given

omit [DecidableEq J] in
theorem State.nonbasic (j : J) (out : j ∉ Set.range b) : Over Q (x j) := by
  by_cases used : j ∈ S
  · rcases q.frozen j used out with zero|endpt
    · rw [zero]; exact over_zero _
    rw [endpt]
    rcases width j with lo|hi
    · rw [lo]; exact over_zero _
    rw [hi]; exact over_one _
  rw [q.rest j used]
  exact given j

theorem State.rhs (a : I) : Over Q (∑ i, (square P b a i:ℚ)*x (b i)) := by
  let R := univ.image b
  have full : Over Q (∑ j, x j*(P a j:ℚ)) := by
    rw [q.total a]
    exact over_sum (fun j _ => (given j).int _)
  have cut : Over Q (∑ j ∈ Rᶜ, x j*(P a j:ℚ)) := by
    apply over_sum
    intro j outside
    have miss : j ∉ Set.range b := by
      rintro ⟨i,rfl⟩
      exact mem_compl.mp outside (mem_image_of_mem _ (mem_univ i))
    exact (q.nonbasic width given j miss).int _
  have ok := full.sub cut
  rw [← sum_add_sum_compl R (fun j => x j * (P a j:ℚ)),add_sub_cancel_right,
    on_basis q.inj] at ok
  simp only [square,Matrix.of_apply]
  simpa only [mul_comm] using ok

theorem State.denominator (j : J) : Over (Q*(square P b).det) (x j) := by
  by_cases used : j ∈ Set.range b
  · obtain ⟨i,rfl⟩ := used
    exact Tableau.integral (square P b) (x ∘ b) Q (q.rhs width given) i
  exact (q.nonbasic width given j used).mul _

end ModularGame.Blend.Pivot
