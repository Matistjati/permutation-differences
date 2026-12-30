import ModularGame.Reserve.Report
import ModularGame.Outputs.Partial

/-!
# Finite output distributions

An interrupted execution contributes zero to every test of the output.
The value at the constant test one is the probability of finishing.
The same input and output types can occur on different branches, with
different laws and with different probabilities of timing out.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

abbrev Pair (I G : Type*) := (I ≃ G) × (I ≃ G)
abbrev Kernel (A : Type*) := ℕ → (A → ℝ) → ℝ
abbrev Answers (I G : Type*) := Kernel (Pair I G)

variable {A B : Type*} {P : A → Prop} {Q : B → Prop} {p : ℝ} {μ : (A → ℝ) → ℝ}
  {q : A → ℝ} {ν : A → (B → ℝ) → ℝ}

theorem weight_nonneg (law : Moment P p μ) : 0 ≤ p := by
  have cmp : μ (fun _ => 0) ≤ μ (fun _ => 1) := law.mono (fun _ _ => zero_le_one)
  simpa only [law.constant,mul_zero,mul_one] using cmp

def Law (P : A → Prop) (s : ℕ → ℝ) (E : Kernel A) :=
  ∀ t, Moment P (s t) (E t) ∧ s t ≤ 1

def Grows (E : Kernel A) :=
  ∀ (u : A → ℝ), (∀ a, 0 ≤ u a) → Monotone (fun t => E t u)

def Settles (E : Kernel A) :=
  ∀ u, ∃ l, Tendsto (fun t => E t u) atTop (nhds l)

def thenDraw (E : Kernel A) (F : A → Kernel B) : Kernel B :=
  fun t u => E t (fun a => F a t u)

variable {s : ℕ → ℝ} {E : Kernel A} {F : A → Kernel B} {r : A → ℕ → ℝ}

theorem Law.weaken (law : Law P s E) (u : A → Prop) (le : ∀ a, P a → u a) :
    Law u s E := fun t => ⟨(law t).1.weaken le,(law t).2⟩

theorem Law.bind (law : Law P s E)
    (out : ∀ a, P a → Law Q (r a) (F a)) :
    Law Q (fun t => E t (fun a => r a t)) (thenDraw E F) := by
  intro t
  exact ⟨cut_compose (law t).1 (fun a ha => (out a ha t).1),
    (cut_upper (law t).1 (fun a ha => (out a ha t).2)).trans (law t).2⟩

theorem Grows.fixed (μ : (A → ℝ) → ℝ) : Grows (fun _ => μ) :=
  fun _ _ _ _ _ => le_rfl

theorem Grows.supported (up : Grows E) (law : Law P s E)
    {u : A → ℝ} (nn : ∀ a, P a → 0 ≤ u a) :
    Monotone (fun t => E t u) := by
  let v (a : A) := max (u a) 0
  have eq (t : ℕ) : E t u = E t v :=
    equal_on (law t).1 (fun a ha => (max_eq_left (nn a ha)).symm)
  simp_rw [eq]
  exact up v (fun _ => le_max_right _ _)

theorem Grows.bind (up : Grows E) (law : Law P s E)
    (out : ∀ a, P a → Law Q (r a) (F a)) (next : ∀ a, P a → Grows (F a)) :
    Grows (thenDraw E F) := by
  intro u nn t k lt
  have low (a : A) (ha : P a) : 0 ≤ F a t u :=
    cut_nonnegative (out a ha t).1 (fun b _ => nn b)
  exact (up.supported law low lt).trans ((law k).1.mono fun a ha => next a ha u nn lt)

theorem Grows.prob (up : Grows E) (law : Law P s E) : Monotone s := by
  have eq (t : ℕ) : E t (fun _ => 1) = s t := ((law t).1.constant 1).trans (mul_one _)
  simpa only [eq] using up _ (fun _ => zero_le_one)

theorem Law.withMass [Finite A] (law : Law P s E) :
    Law (fun a => P a ∧ ∃ t, 0 < mass (E t) a) s E := by
  intro t
  exact ⟨(restrict_positive (law t).1).weaken (fun _ h => ⟨h.1,t,h.2⟩),(law t).2⟩

end ModularGame.Outputs
