import ModularGame.Outputs.Converge

/-!
# Relating the exact output law to its numerical bounds

The certificate carries both the computed finite expected charge
and the envelope. They coincide except where a recursive call's
postprocessing or that of a descendant is bounded uniformly.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

structure Records {A : Type*} (P : A → Prop) (r : Report) (E : Kernel A) (paid : ℕ → ℝ) :
    Prop where
  distribution : ∃ s, Law P s E ∧ ∀ t, r.done t ≤ s t
  settled : Settles E
  bounded : ∀ t, paid t ≤ r.cost t
  tends : ∃ c, Tendsto paid atTop (nhds c)

variable {A : Type*} {P Q : A → Prop} {r : Report} {paid : ℕ → ℝ} {E : Kernel A}

theorem Records.basic (h : Law P r.done E) (limit : Settles E) (lim : r.Limits) :
    Records P r E r.cost :=
  ⟨⟨r.done,h,fun _ => le_rfl⟩,limit,fun _ => le_rfl,r.pay,lim.1⟩

theorem Records.weaken (run : Records P r E paid) (le : ∀ a, P a → Q a) :
    Records Q r E paid := by
  obtain ⟨⟨s,h,low⟩,stable,bound,lim⟩ := run
  exact ⟨⟨s,h.weaken Q le,low⟩,stable,bound,lim⟩

theorem Records.add (run : Records P r E paid) (z : ℝ) :
    Records P (r.add z) E (fun t => z+paid t) := by
  obtain ⟨law,lim,hi,c,work⟩ := run
  exact ⟨law,lim,fun t => add_le_add le_rfl (hi t),_,work.const_add z⟩

/-- The probability of returning a pair tends to one. The distribution
on pairs converges on every test and its support satisfies the stated
input-output relation. -/
def Finishes {A : Type*} (P : A → Prop) (E : Kernel A) (paid : ℕ → ℝ) (b : ℝ) :=
  (∃ q, Law P q E ∧ Tendsto q atTop (nhds 1)) ∧
  (∃ μ, Moment P 1 μ ∧ ∀ u, Tendsto (fun t => E t u) atTop (nhds (μ u))) ∧
  ∃ c, Tendsto paid atTop (nhds c) ∧ c ≤ b

theorem Records.finishes [Finite A] (run : Records P r E paid)
    (lim : r.Limits) (one : r.chance = 1) {b : ℝ} (le : r.pay ≤ b) :
    Finishes P E paid b := by
  obtain ⟨⟨q,h,lo⟩,stable,bound,c,cost⟩ := run
  have done := lim.2
  rw [one] at done
  have ends : Tendsto q atTop (nhds 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    done tendsto_const_nhds lo (fun t => (h t).2)
  exact ⟨⟨q,h,ends⟩,stable.limit h ends,c,cost,(le_of_tendsto_of_tendsto'
    cost lim.1 bound).trans le⟩

theorem Finishes.exists [Finite A] {b : ℝ} (h : Finishes P E paid b) :
    ∃ a, P a ∧ ∃ t, 0 < mass (E t) a := by
  obtain ⟨q,law,lim⟩ := h.1
  obtain ⟨t,positive⟩ := (lim.eventually (lt_mem_nhds zero_lt_one)).exists
  obtain ⟨a,pos,ha⟩ := (law t).1.exists_positive positive
  exact ⟨a,ha,t,pos⟩

end ModularGame.Outputs
