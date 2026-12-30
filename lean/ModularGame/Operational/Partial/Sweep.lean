import ModularGame.Operational.Sweep
import ModularGame.Operational.Partial.Commit

/-!
# Acceptance on the actual greedy output

For any sampled walk array and any completion policy, every endpoint
is represented by a legal offer. We test for empty populations before
sampling. The proof compares mass with the earlier filtered rate,
without requiring the surviving matchings to have the earlier law.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Operational.Early
open Virtual Samples Scale Long

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {X : Finset I}
  {w Q R : ℕ} {h : G} {E : Finset G} {p : G → Offer I G}

def act (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (ready : ∀ a ∈ E, (p a).Valid M x h X a) (w Q : ℕ) :
    Action E M.holes (markedHoles M x h p) (conflicts M p E)
      (Support.Reached x M.holes.card w Q R) :=
  fun _ A run => Spin.test (0 < A.card) fun pos =>
    let out := asResult (Virtual.mirror M p E) run pos
    let choice := chosen_of_result dis ready out
    (keep ok choice R).spin ok le w Q

theorem act_mass (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (ready : ∀ a ∈ E, (p a).Valid M x h X a)
    (ep : 0 < E.card) (mp : 0 < M.holes.card)
    (many : M.holes.card*Q ≤ 32*moment 256 w*E.card) :
    packRate E M.holes (markedHoles M x h p) (conflicts M p E) (ratio 5 w) ≤
      (sweep ep mp (act ok le dis ready w Q)).mass := by
  refine sweep_mass ep mp _ ?_ (Virtual.mirror M p E)
  intro k A run out
  have pos := Nat.pos_of_mul_pos_left ((Nat.mul_pos ep mp).trans_le out.size)
  rw [act,Spin.test,dite_eq_left pos]
  exact Kept.spin_mass _ ok le many out

def scan (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) (policy : Policy x X Q (time w))
    (h : G) (z : Experiment M x X Q (time w)) :
    Spin (Support.Reached x M.holes.card w Q R) :=
  let E := surviving (policy.complete M) (values x X) h z
  Spin.test (0 < E.card) fun ep =>
    have sel := (policy.selected M ok h z ep).choose_spec
    sweep ep mp (act ok le dis (p:=policy.propose M h z)
      (fun a ha => (sel.chosen a ha).2.1) w Q)

theorem scan_mass (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) (policy : Policy x X Q (time w))
    (h : G) (z : Experiment M x X Q (time w)) :
    score M x X Q (time w) (moment 256 w) (Scale.load 5 w Q) (ratio 5 w)
      (policy.complete M) h z (policy.propose M h z) ≤ (scan ok le dis mp policy h z).mass := by
  unfold score
  split
  next good =>
    simp only [scan,Spin.test,dite_eq_left good.pos]
    exact act_mass ok le dis _ good.pos mp good.size
  exact Spin.nn _

variable [Nonempty ↥X]

def play (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) (policy : Policy x X Q (time w)) :
    Spin (Support.Reached x M.holes.card w Q R) :=
  Spin.draw (fun h => Spin.draw (scan ok le dis mp policy h))

theorem play_mass (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) (policy : Policy x X Q (time w)) :
    policy.rate (moment 256 w) (Scale.load 5 w Q) (ratio 5 w) M ≤
      (play ok le dis mp policy).mass :=
  Samples.mono (fun h => Samples.mono (fun z => scan_mass ok le dis mp policy h z))

end ModularGame.Operational.Early
