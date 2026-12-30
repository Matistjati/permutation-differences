import ModularGame.Outputs.Partial

/-!
# Independent child processes with a common cutoff

Output tuples are indexed by the child calls. A tuple that violates
one support condition has zero weight at every cutoff, so convergence
of the final test is needed only for legal tuples.
-/
open Finset Filter
open scoped Classical
noncomputable section
namespace ModularGame.Outputs
open Support

variable {J A : Type*} [Fintype J] [Fintype A]
  {P : J → A → Prop} {p : J → ℝ} {μ : J → (A → ℝ) → ℝ}

def product (μ : J → (A → ℝ) → ℝ) (u : (J → A) → ℝ) :=
  ∑ a : J → A, u a * ∏ j, mass (μ j) (a j)

omit [Fintype A] in
theorem product_zero (laws : ∀ j, Moment (P j) (p j) (μ j))
    {a : J → A} (bad : ¬ ∀ j, P j (a j)) : ∏ j, mass (μ j) (a j) = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp bad
  exact prod_eq_zero (mem_univ j) (le_antisymm (le_of_not_gt (fun h => hj ((laws j).supported h)))
    ((laws j).nonneg _))

omit [Fintype J] in
theorem product_ge (nn : ∀ j, 0 ≤ p j) (le : ∀ j, p j ≤ 1) (S : Finset J) :
    (∏ j ∈ S, p j) ≤ 1 ∧ 1 - ∑ j ∈ S, (1 - p j) ≤ ∏ j ∈ S, p j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [prod_insert hj,sum_insert hj]
    refine ⟨(mul_le_of_le_one_right (nn j) ih.1).trans (le j),?_⟩
    have := mul_nonneg (sub_nonneg.mpr (le j)) (sub_nonneg.mpr ih.1)
    linarith only [this,ih.2]

theorem product_law (laws : ∀ j, Moment (P j) (p j) (μ j)) (le : ∀ j, p j ≤ 1) :
    Moment (fun a : J → A => ∀ j, P j (a j)) (∏ j, p j) (product μ) ∧
    (∏ j, p j) ≤ 1 ∧ 1 - ∑ j, (1 - p j) ≤ ∏ j, p j := by
  have nn (j : J) : 0 ≤ p j := by
    rw [← (laws j).total]
    exact sum_nonneg (fun _ _ => (laws j).nonneg _)
  have total : (∑ a : J → A, ∏ j, mass (μ j) (a j)) = ∏ j, p j := by
    rw [← Fintype.prod_sum (κ:=fun _ : J => A) (fun j => mass (μ j))]
    exact prod_congr rfl fun j _ => (laws j).total
  refine ⟨⟨?_,?_,?_,?_,?_⟩,product_ge nn le univ⟩
  · intro c
    rw [product,← mul_sum,total,mul_comm]
  · intro u v cmp
    apply sum_le_sum
    intro a _
    by_cases ok : ∀ j, P j (a j)
    · exact mul_le_mul_of_nonneg_right (cmp a ok)
        (prod_nonneg fun j _ => (laws j).nonneg _)
    simp only [product_zero laws ok,mul_zero,le_refl]
  · intro u v
    simp only [product,add_mul,sum_add_distrib]
  · intro c u
    simp only [product,mul_assoc,mul_sum]
  intro u v lim
  unfold product
  refine tendsto_finsetSum _ ?_
  intro a _
  by_cases ok : ∀ j, P j (a j)
  · exact (lim a ok).mul_const _
  simp only [product_zero laws ok,mul_zero]
  exact tendsto_const_nhds

variable {d : J → ℕ → ℝ} {cut : J → (A → ℝ) → ℕ → ℝ}
  {u : ℕ → (J → A) → ℝ} {v : (J → A) → ℝ}

theorem product_varies
    (laws : ∀ j t, Moment (P j) (d j t) (fun f => cut j f t))
    (lim : ∀ j f, Tendsto (cut j f) atTop (nhds (μ j f)))
    (test : ∀ a : J → A, (∀ j, P j (a j)) → Tendsto (fun t => u t a) atTop (nhds (v a))) :
    Tendsto (fun t => product (fun j f => cut j f t) (u t)) atTop (nhds (product μ v)) := by
  unfold product
  refine tendsto_finsetSum _ ?_
  intro a _
  have law : Tendsto (fun t => ∏ j, mass (fun f => cut j f t) (a j))
      atTop (nhds (∏ j, mass (μ j) (a j))) :=
    tendsto_finsetProd _ (f:=fun j t => mass (fun f => cut j f t) (a j)) (fun j _ => lim j _)
  by_cases ok : ∀ j, P j (a j)
  · exact (test a ok).mul law
  have zero (t : ℕ) : ∏ j, mass (fun f => cut j f t) (a j) = 0 :=
    product_zero (fun j => laws j t) ok
  have last : ∏ j, mass (μ j) (a j) = 0 := by
    simp only [zero] at law
    exact tendsto_nhds_unique law tendsto_const_nhds
  simp only [zero,last,mul_zero]
  exact tendsto_const_nhds

theorem product_mono (laws : ∀ j t, Moment (P j) (d j t) (fun f => cut j f t))
    (inc : ∀ j f, (∀ a, 0 ≤ f a) → Monotone (cut j f))
    (nn : ∀ t a, (∀ j, P j (a j)) → 0 ≤ u t a)
    (test : ∀ a, (∀ j, P j (a j)) → Monotone (fun t => u t a)) :
    Monotone (fun t => product (fun j f => cut j f t) (u t)) := by
  intro s t st
  apply sum_le_sum
  intro a _
  by_cases ok : ∀ j, P j (a j)
  · have mono : Monotone (fun t => ∏ j, mass (fun f => cut j f t) (a j)) :=
      Monotone.finsetProd (f:=fun j t => mass (fun f => cut j f t) (a j))
        (fun j _ => inc j _ (by intro x; split <;> norm_num))
        (fun j _ t => (laws j t).nonneg _)
    exact mul_le_mul (test a ok st) (mono st)
      (prod_nonneg fun j _ => (laws j s).nonneg _) (nn t a ok)
  simp only [product_zero (fun j => laws j s) ok,product_zero (fun j => laws j t) ok,
    mul_zero,le_refl]

end ModularGame.Outputs
