import ModularGame.Outputs.Records
import ModularGame.Outputs.Product
import ModularGame.Reserve.Series

/-!
# Simultaneously successful calls

Independent subcalls give a product of subprobability laws. The
mass at a tuple is zero if any call times out. This is sufficient
to apply the uniform continuation envelope to the actual return law.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

variable {A B J : Type*} {P : A → Prop} {p : ℝ} {μ : (A → ℝ) → ℝ}

theorem image_law (law : Moment P p μ) (k : A → B) :
    Moment (fun b => ∃ a, P a ∧ k a = b) p (fun u => μ (fun a => u (k a))) := by
  refine ⟨law.constant,?_,fun u v => law.plus _ _,fun c u => law.scale _ _,?_⟩
  · intro u v cmp
    exact law.mono (fun a ha => cmp _ ⟨a,ha,rfl⟩)
  intro u v lim
  exact law.tends (u:=fun t a => u t (k a)) (v:=fun a => v (k a))
    (fun a ha => lim _ ⟨a,ha,rfl⟩)

def Simultaneous (P : A → Prop) (E : Kernel A) :=
  ∀ (u : ℕ → A → ℝ), (∀ a, P a → ∃ b, Tendsto (fun t => u t a) atTop (nhds b)) →
    ∃ c, Tendsto (fun t => E t (u t)) atTop (nhds c)

variable [Fintype J] [Fintype A]
  {valid : J → A → Prop} {kids : J → Report} {paid : J → ℕ → ℝ} {out : J → Kernel A}

def tuples (valid : J → A → Prop) (pack : (J → A) → B) (b : B) :=
  ∃ a, (∀ j, valid j (a j)) ∧ pack a = b

def together (out : J → Kernel A) (pack : (J → A) → B) : Kernel B :=
  fun t u => product (fun j => out j t) (fun a => u (pack a))

theorem together_law (runs : ∀ j, Records (valid j) (kids j) (out j) (paid j))
    (pack : (J → A) → B) :
    (∃ q, Law (tuples valid pack) q (together out pack) ∧
      ∀ t, 1-failures kids t ≤ q t) ∧
    Simultaneous (tuples valid pack) (together out pack) := by
  classical
  choose d laws lo using fun j => (runs j).distribution
  constructor
  · refine ⟨fun t => ∏ j, d j t,?_,?_⟩
    · intro t
      obtain ⟨h,hi,_⟩ := product_law (fun j => (laws j t).1) (fun j => (laws j t).2)
      exact ⟨image_law h pack,hi⟩
    intro t
    obtain ⟨_,_,lower⟩ := product_law (fun j => (laws j t).1) (fun j => (laws j t).2)
    exact le_trans (sub_le_sub_left (sum_le_sum
      (fun j _ => sub_le_sub_left (lo j t) 1)) 1) lower
  intro u lim
  choose! v test using lim
  choose μ every using fun j => (runs j).settled
  refine ⟨_,product_varies (u:=fun t a => u t (pack a)) (v:=fun a => v (pack a))
    (cut:=fun j f t => out j t f) (μ:=μ) (P:=valid) (d:=d)
    (fun j t => (laws j t).1) every (fun a ha => test _ ⟨a,ha,rfl⟩)⟩

end ModularGame.Outputs
