import ModularGame.Support.Sampling

/-!
# An exact limit for the pool acquisition procedure

Truncate the number of attempts at every exchange by the same
integer. The expected work counts every attempt. A sample that
does not finish contributes zero to any terminal test.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support
open Matching Mixing Trade

abbrev Tests (I G : Type*) := Test I G → ℕ → ℝ

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d : ℕ} {eval : Law I G} {c : ℝ} {cost : ℕ → ℝ} {sample : Tests I G}

inductive Truncated (x : I → G) (Z : Finset I) (m : ℕ) :
    Matching I G → Finset I → ℕ → Law I G → ℝ → Tests I G → (ℕ → ℝ) → Prop
  | done {M : Matching I G} {X : Finset I} (a : Held x Z m M X) :
      Truncated x Z m M X 0 (fun pay => pay M X) 0 (fun pay _ => pay M X) (fun _ => 0)
  | next {M : Matching I G} {X : Finset I} {j : I} {f : G → G → G}
      {i : G × G → I} {P : G × G → Matching I G} {d : ℕ}
      {child : G×G → Law I G} {c : G×G → ℝ}
      {sample : G×G → Tests I G} {cost : G×G → ℕ → ℝ}
      (a : Held x Z m M X) (b : Pickup x Z M X j f i P)
      (pos : 0 < (choices x Z M j f).card)
      (step : ∀ p ∈ choices x Z M j f, Truncated x Z m (P p) (insert (i p) X) d
        (child p) (c p) (sample p) (cost p)) :
      Truncated x Z m M X (d+1) (average (choices x Z M j f) child)
        (Retry.mean (events M) (choices x Z M j f) 1
          (fun p => charge M x p + c p))
        (fun pay t => Retry.truncate (events M) (choices x Z M j f) 0
          (fun p => sample p pay t) t)
        (fun t => Retry.truncate (events M) (choices x Z M j f) 1
          (fun p => charge M x p + cost p t) t)

theorem Sampling.truncated (run : Sampling x Z m M X d eval c) :
    ∃ sample cost, Truncated x Z m M X d eval c sample cost := by
  induction run with
  | done a => exact ⟨_,_,.done a⟩
  | @next M X j f i P d child c a b pos step ih =>
    have each (p : G × G) : ∃ sample cost, p ∈ choices x Z M j f →
        Truncated x Z m (P p) (insert (i p) X) d (child p) (c p) sample cost := by
      by_cases hp : p ∈ choices x Z M j f
      · obtain ⟨sample,cost,proof⟩ := ih p hp
        exact ⟨sample,cost,fun _ => proof⟩
      exact ⟨fun _ _ => 0,fun _ => 0,fun h => False.elim (hp h)⟩
    choose sample cost proof using each
    exact ⟨_,_,.next a b pos proof⟩

theorem Truncated.tends (run : Truncated x Z m M X d eval c sample cost) :
    (∀ pay, Tendsto (sample pay) atTop (nhds (eval pay))) ∧ Tendsto cost atTop (nhds c) := by
  induction run with
  | done => exact ⟨fun _ => tendsto_const_nhds,tendsto_const_nhds⟩
  | @next M X j f i P d child c sample cost a b pos step ih =>
    have sub : choices x Z M j f ⊆ events M := filter_subset _ _
    refine ⟨?_,Retry.iterated_limit sub pos 1
      (c:=fun p t => charge M x p + cost p t)
      (fun p hp => (ih p hp).2.const_add _)⟩
    intro pay
    have le := Retry.iterated_limit sub pos 0
      (c:=fun p t => sample p pay t) (pay:=fun p => child p pay)
      (fun p hp => (ih p hp).1 pay)
    simpa only [Retry.mean,mul_zero,zero_add,average] using le

end ModularGame.Support
