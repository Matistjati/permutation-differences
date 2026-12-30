import ModularGame.Operational.Partial.Nested

/-!
# Increasing probability of individual outcomes

A successful history before one cap still succeeds at any larger
cap. This also guarantees that every outcome at a finite cap has
positive weight in the accepted law whenever it has positive
weight at that cap.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support
open Matching Mixing

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d : ℕ} {eval : Law I G} {c : ℝ} {cost : ℕ → ℝ} {sample : Tests I G}

theorem Truncated.increases (run : Truncated x Z m M X d eval c sample cost)
    {u : Test I G} (nn : ∀ N T, Held x Z m N T → 0 ≤ u N T) :
    Monotone (sample u) := by
  induction run with
  | done a => exact monotone_const
  | @next M X j f i P d child c sample cost a b pos step ih =>
    have sub : choices x Z M j f ⊆ events M := filter_subset _ _
    apply Outputs.truncated_mono sub pos (fun p t => sample p u t) _ ih
    intro p hp t
    exact Reserve.cut_nonnegative ((step p hp).law t).1
      (u:=fun z => u z.1 z.2) (fun _ hz => nn _ _ hz.1)

theorem Truncated.dominated (run : Truncated x Z m M X d eval c sample cost)
    {u : Test I G} (nn : ∀ N T, Held x Z m N T → 0 ≤ u N T) (t : ℕ) :
    sample u t ≤ eval u :=
  ge_of_tendsto (run.tends.1 u) (eventually_ge_atTop t |>.mono (fun _ h => run.increases nn h))

end ModularGame.Support

namespace ModularGame.Operational.Early
open Samples Scale Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d w Q R : ℕ} {a : Law I G} {c : ℝ} {cost : ℕ → ℝ} {sample : Tests I G}

theorem passed_positive (tr : Truncated x Z m M X d a c sample cost)
    (policy : ∀ T, Policy x T Q (time w)) (t : ℕ) {N : Matching I G}
    (pos : 0 < Support.mass (passed sample R policy t) N) :
    0 < Support.mass (output x w Q R policy a) N := by
  classical
  apply pos.trans_le
  let v (U : Matching I G) : ℝ := if U = N then 1 else 0
  refine tr.dominated (u:=fun B T => phase B R (policy T) v) ?_ t
  intro B T held
  exact Reserve.cut_nonnegative (phase_law held.ok R (policy T))
    (fun U _ => by unfold v; split <;> norm_num)

end ModularGame.Operational.Early
