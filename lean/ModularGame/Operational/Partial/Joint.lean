import ModularGame.Operational.Partial.Phase

/-!
# Statewise trial guarantees without the analysis events

Averaging over the trades and mixing moves compares acceptance
probabilities. The new continuation operator has its own law on
the actual successful outputs. The old law is only a comparison
for the scalar probability.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Samples Scale Support

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m w Q R d F : ℕ} {a : Law I G} {c : ℝ}

def rate (x : I → G) (w Q R : ℕ) (policy : ∀ T, Policy x T Q (time w)) : Test I G :=
  fun N T => mass N R (policy T)

def output (x : I → G) (w Q R : ℕ) (policy : ∀ T, Policy x T Q (time w)) (a : Law I G)
    (u : Matching I G → ℝ) :=
  a (fun N T => phase N R (policy T) u)

theorem output_law (run : Acquisition x Z m M d a c) (R : ℕ)
    (policy : ∀ T, Policy x T Q (time w)) :
    Moment (Reached x m w Q R) (a (rate x w Q R policy)) (output x w Q R policy a) := by
  refine run.tree.bind (eval:=fun N T => phase N R (policy T)) ?_
  intro N T held _
  have law := phase_law held.ok R (policy T)
  rwa [held.holes] at law

theorem compare (run : Acquisition x Z m M d a c) (mp : 0 < m) (le : R ≤ m) (dp : 0 < d)
    (policy : ∀ T, Policy x T Q (time w)) :
    a (result x w 5 Q 1 policy) ≤ a (rate x w Q R policy) ∧
      a (rate x w Q R policy) ≤ 1 := by
  constructor
  · apply run.tree.mono
    intro N T held count
    have pos : 0 < T.card := by rw [count]; omega
    let _ := (card_pos.mp pos).to_subtype
    exact mass_lower held.ok (by rw [held.holes]; exact le) held.apart
      (by rw [held.holes]; exact mp) (policy T)
  refine (run.tree.mono (v:=fun _ _ => 1) ?_).trans_eq (run.tree.const 1)
  intro N T held _
  exact mass_upper held.ok (by rw [held.holes]; exact mp) R (policy T)

variable [Fintype I]

theorem retry (run : Acquisition x Z m M d a c)
    (size : Fintype.card I = Fintype.card G)
    (range : Range (Fintype.card G) m d w 5 Q)
    (cap : ∀ v, freq Z x v ≤ F) (many : Q*F ≤ 1*Z.card) (pop : 0 < Z.card)
    (le : R ≤ m) (policy : ∀ T, Policy x T Q (time w)) :
    let p := a (rate x w Q R policy)
    let b := c + a (work x w Q)
    1/8 ≤ p ∧ p ≤ 1 ∧ b/p * Z.card ≤ 304*(Fintype.card G:ℝ)^2*w := by
  intro p b
  obtain ⟨cmp,upper⟩ := compare run range.mp le range.nonempty policy
  have low : 1/8 ≤ p := (run.success range cap many pop policy).1.trans cmp
  have pos : 0 < p := by linarith
  refine ⟨low,upper,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  have pay : b*Z.card ≤ 38*(Fintype.card G:ℝ)^2*w := run.cost size range
  linarith only [pay,mul_le_mul_of_nonneg_left low
    (show 0 ≤ (Fintype.card G:ℝ)^2*w by positivity)]

end ModularGame.Operational.Early
