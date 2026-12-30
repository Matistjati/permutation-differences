import ModularGame.FreshDraw

/-!
# Collision counts for independent finite draws

Each coordinate takes an independent uniform sample from the same
nonempty set. The map from a sample to an endpoint may vary with
the coordinate.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Smooth

variable {α G J : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype J] [DecidableEq J]

def hit (v w : G) : ℝ := if v = w then 1 else 0

def law (f : α → G) (w : G) := avg (fun z => hit (f z) w)

def counts (f : J → α → G) (x : J → α) (w : G) := ∑ i, hit (f i (x i)) w

def meanCounts (f : J → α → G) (w : G) := ∑ i, law (f i) w

omit [Nonempty α] in
theorem law_nn (f : α → G) (w : G) : 0 ≤ law f w := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => by unfold hit; split <;> simp

theorem pair (f : J → α → G) (w : G) (i j : J) :
    avg (fun x : J → α => hit (f i (x i)) w * hit (f j (x j)) w) ≤
      law (f i) w * law (f j) w + (if i=j then law (f i) w else 0) := by
  by_cases eq : i = j
  · subst j
    have once (v : G) : hit v w * hit v w = hit v w := by unfold hit; split <;> simp
    simp only [once,ite_true]
    rw [single i (fun z => hit (f i z) w)]
    exact le_add_of_nonneg_left (mul_nonneg (law_nn (f i) w) (law_nn (f i) w))
  · rw [ite_eq_right eq,add_zero]
    exact (distinct eq (fun z => hit (f i z) w) (fun z => hit (f j z) w)).le

theorem second (f : J → α → G) (w : G) :
    avg (fun x => (counts f x w)^2) ≤ (meanCounts f w)^2 + meanCounts f w := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => pair f w i j))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul] at h
  simp only [counts,sq,sum_mul,mul_sum,total]
  rw [sum_comm]
  exact h

variable [Fintype G]

theorem law_mass (f : α → G) : ∑ w, law f w = 1 := by
  unfold law
  rw [← total (fun z w => hit (f z) w)]
  simp [hit,constant]

omit [DecidableEq J] in
theorem mean_mass (f : J → α → G) :
    ∑ w, meanCounts f w = Fintype.card J := by
  unfold meanCounts
  rw [sum_comm]
  simp [law_mass]

theorem collisions (f : J → α → G) :
    avg (fun x => quad (counts f x)) ≤ quad (meanCounts f) + Fintype.card J := by
  simp only [quad_sum,total]
  have h := sum_le_sum (s:=univ) (fun w _ => second f w)
  rw [sum_add_distrib,mean_mass] at h
  exact h

end ModularGame.Samples
