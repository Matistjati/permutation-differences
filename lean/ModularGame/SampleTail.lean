import ModularGame.SampleLoss
import ModularGame.Tail

/-!
# Simultaneous load bounds by exponential moments

Storage for a resource is consumed at most once per sample. For
each resource, samples are independent while their laws can vary.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Samples

variable {α J V : Type*} [Fintype α] [Nonempty α] [Fintype J] [DecidableEq J]
  {c d : ℝ} {Y : J → α → ℝ}

omit [Nonempty α] in
theorem factor (f : J → α → ℝ) :
    avg (fun z : J → α => ∏ i, f i (z i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,card_univ]
  rw [← Fintype.prod_sum f]

theorem exponential (nn : ∀ i a, 0 ≤ Y i a) (le : ∀ i a, Y i a ≤ 1) :
    avg (fun z : J → α => Real.exp (∑ i, Y i (z i))) ≤ Real.exp (2*∑ i, avg (Y i)) := by
  simp only [Real.exp_sum,mul_sum]
  rw [factor (fun i a => Real.exp (Y i a))]
  apply prod_le_prod₀
  · intro i _
    exact div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
  intro i _
  have bound := mono (fun a => exp_linear (nn i a) (le i a))
  rw [add,constant,scale,add_comm] at bound
  exact bound.trans (Real.add_one_le_exp _)

omit [Nonempty α] in
theorem markov (f : α → ℝ) (nn : ∀ i, 0 ≤ f i) (dp : 0 < d) :
    avg (fun i => flag (d < f i)) ≤ avg f / d := by
  rw [le_div_iff₀ dp,← right]
  apply mono
  intro i
  by_cases high : d < f i
  · rw [flag_of high,one_mul]
    exact high.le
  rw [flag_not high,zero_mul]
  exact nn i

theorem single_tail (nn : ∀ i a, 0 ≤ Y i a) (le : ∀ i a, Y i a ≤ 1)
    (bound : ∑ i, avg (Y i) ≤ c) (d : ℝ) :
    avg (fun z : J → α => flag (d < ∑ i, Y i (z i))) ≤ Real.exp (2*c-d) := by
  have above := markov (fun z : J → α => Real.exp (∑ i, Y i (z i)))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos d)
  simp only [Real.exp_lt_exp] at above
  rw [Real.exp_sub]
  exact above.trans (div_le_div_of_nonneg_right ((exponential nn le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound (by norm_num)))) (Real.exp_pos _).le)

variable [Fintype V] {P : V → J → α → Prop}

def load (P : V → J → α → Prop) (z : J → α) (v : V) :=
  ∑ i, flag (P v i (z i))

def Low (P : V → J → α → Prop) (d : ℝ) (z : J → α) := ∀ v, load P z v ≤ d

theorem load_tail (bound : ∀ v, ∑ i, avg (fun a => flag (P v i a)) ≤ c) (d : ℝ) :
    avg (fun z => flag (¬ Low P d z)) ≤ Fintype.card V * Real.exp (2*c-d) := by
  have one (v : V) :
      avg (fun z => flag (d < load P z v)) ≤ Real.exp (2*c-d) := by
    refine single_tail (Y:=fun i a => flag (P v i a)) (fun _ _ => flag_nn _)
      (fun _ _ => ?_) (bound v) d
    unfold flag
    split <;> norm_num
  have line (z : J → α) : flag (¬ Low P d z) ≤ ∑ v, flag (d < load P z v) := by
    unfold Low
    push Not
    exact union _
  apply (mono line).trans
  rw [total]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun v _ => one v)

end ModularGame.Samples
