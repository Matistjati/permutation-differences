import ModularGame.Long.Paths

/-!
# Dyadic test distributions fixed before the experiment

At the first scale the test uses the unsmoothed supply. Every
later test convolves it with a predetermined probability kernel
whose largest atom is at most the reciprocal of the scale.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Flow

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {D : Finset G} {μ ν f : G → ℝ} {d h Q j k s t r : ℕ} {tests : List (Stage G)}

def point (x : G) : ℝ := if x = 0 then 1 else 0

def applyKernel (f μ : G → ℝ) (x : G) := ∑ y, f y * μ (x-y)

theorem at_point (f : G → ℝ) : applyKernel f point = f := by
  funext x
  simp [applyKernel,point,sub_eq_zero]

theorem point_kernel : Kernel 1 (point (G:=G)) := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro v
    unfold point
    split <;> norm_num
  · simp [point]
  intro v
  unfold point
  split <;> norm_num

omit [DecidableEq G] in
theorem compose (f μ ν : G → ℝ) :
    smooth (applyKernel f μ) ν = applyKernel f (smooth μ ν) := by
  funext x
  simp only [smooth,applyKernel,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro v _
  rw [show x-v-t=x-t-v by abel]
  ring

inductive Scheme (D : Finset G) (d h : ℕ) :
    ℕ → ℕ → (G → ℝ) → List (Stage G) → Prop
  | start (pos : 0 < d) :
      Scheme D d h 0 d point [(d,point)]
  | step {j k s t : ℕ} {μ ν : G → ℝ} {tests : List (Stage G)}
      (prev : Scheme D d h j s μ tests) (kernel : Kernel t ν)
      (growth : t ≤ 2*s) (rad : k*d ≤ h*t) (supp : ∀ v, ν v ≠ 0 → Ball D k v) :
      Scheme D d h (j+1) t (smooth μ ν) ((t,smooth μ ν) :: tests)

theorem Scheme.last (a : Scheme D d h j s μ tests) :
    0 < s ∧ 0 < d ∧ (s,μ) ∈ tests ∧ ∃ b, Kernel b μ := by
  induction a with
  | start pos => exact ⟨pos,pos,by simp,1,point_kernel⟩
  | step _ ker _ _ _ ih =>
    obtain ⟨b,k⟩ := ih.2.2.2
    exact ⟨ker.pos,ih.2.1,by simp,_,k.conv ker⟩

theorem Scheme.length (a : Scheme D d h j s μ tests) : tests.length = j+1 := by
  induction a with
  | start => rfl
  | step _ _ _ _ _ ih => rw [List.length_cons,ih]

theorem Scheme.kernels (a : Scheme D d h j s μ tests) :
    ∀ p ∈ tests, (p.1 = d ∧ p.2 = point) ∨ Kernel p.1 p.2 := by
  induction a with
  | start pos => simp
  | step prev ker _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · obtain ⟨_,u⟩ := prev.last.2.2.2
      exact .inr (u.conv ker)
    exact ih _ old

theorem construct (dp : 0 < d) (lo : d ≤ Q)
    (moves : ∀ t, d ≤ t → t ≤ Q → ∃ k, t ≤ (ball D k).card ∧ k*d ≤ h*t) (j : ℕ) :
    ∃ (μ : G → ℝ) (tests : List (Stage G)),
      Scheme D d h j (min (2^j * d) Q) μ tests ∧ ∀ p ∈ tests, p.1 ≤ Q := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul,min_eq_left lo]
    exact ⟨_,_,.start dp,by simpa using lo⟩
  | succ j ih =>
    obtain ⟨μ,tests,prev,small⟩ := ih
    let s := 2^j * d
    let t := min (2^(j+1) * d) Q
    have low : d ≤ s := Nat.le_mul_of_pos_left _ (by positivity)
    have eq : t = min (2*s) Q := by unfold t s; rw [pow_succ',mul_assoc]
    have first : d ≤ t := by rw [eq]; omega
    have high : t ≤ Q := min_le_right _ _
    have growth : t ≤ 2 * min (2^j * d) Q := by
      change t ≤ 2*min s Q
      rw [eq]
      omega
    obtain ⟨k,card,rad⟩ := moves t first high
    obtain ⟨ν,ker,supp⟩ := supported (dp.trans_le first) card
    refine ⟨_,_,.step prev ker growth rad supp,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · exact high
    exact small p old

theorem scheme (ne : D.Nonempty) (big : Fintype.card G < 2^j)
    (dp : 0 < d) (lo : d ≤ Q) (hi : Q ≤ (reach D).card)
    (seed : d ≤ 2*(ball D r).card) :
    ∃ (μ : G → ℝ) (tests : List (Stage G)),
      Scheme D d (3*(2*r+1)) j Q μ tests ∧ ∀ p ∈ tests, p.1 ≤ Q := by
  have done : Q ≤ 2^j * d := hi.trans ((card_le_univ _).trans
    (big.le.trans (Nat.le_mul_of_pos_right _ dp)))
  have run := construct dp lo (fun t tl th => radius_bound dp tl (th.trans hi) ne seed) j
  rw [min_eq_right done] at run
  exact run

end ModularGame.Long
