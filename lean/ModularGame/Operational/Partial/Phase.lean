import ModularGame.Operational.Partial.Sweep

/-!
# Mixing and the uniform comparison for each legal starting state

The expectation operator takes a total function of a matching. The
extension to states outside its support is arbitrary. The proof of
play_at shows the extension is never used in a real trial.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Operational.Early
open Virtual Samples Scale Long

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M N : Matching I G} {x : I → G} {X Z : Finset I}
  {w Q R m : ℕ}

def playAt (M : Matching I G) (R : ℕ) (policy : Policy x X Q (time w)) :
    Spin (Support.Reached x M.holes.card w Q R) :=
  if ready : M.Valid x ∧ R ≤ M.holes.card ∧ Disjoint M.used X ∧
      0 < M.holes.card ∧ Nonempty ↥X then
    haveI := ready.2.2.2.2
    play ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1 policy
  else Spin.reject _

theorem play_at (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) [ne : Nonempty ↥X] (policy : Policy x X Q (time w)) :
    playAt M R policy = play ok le dis mp policy := by
  rw [playAt,dite_eq_left ⟨ok,le,dis,mp,ne⟩]

def phase (M : Matching I G) (R : ℕ) (policy : Policy x X Q (time w))
    (u : Matching I G → ℝ) :=
  Mixing.forecast x (fun N => (playAt N R policy).next u) (Few.steps M.holes.card w) M

def mass (M : Matching I G) (R : ℕ) (policy : Policy x X Q (time w)) :=
  Mixing.forecast x (fun N => (playAt N R policy).mass) (Few.steps M.holes.card w) M

theorem phase_law (ok : M.Valid x) (R : ℕ) (policy : Policy x X Q (time w)) :
    Support.Moment (Support.Reached x M.holes.card w Q R)
      (mass M R policy) (phase M R policy) := by
  refine Support.Moment.forecast ok _ (eval:=fun N => (playAt N R policy).next) ?_
  intro N valid same
  have count : N.holes.card = M.holes.card := by
    rw [valid.card_holes,same,ok.card_holes]
  rw [← count]
  exact (playAt N R policy).moment

theorem mass_upper (ok : M.Valid x) (mp : 0 < M.holes.card)
    (R : ℕ) (policy : Policy x X Q (time w)) :
    mass M R policy ≤ 1 :=
  (Mixing.forecast_mono x (fun N => (playAt N R policy).le) M _).trans_eq
    (Append.forecast_const ok mp 1 _)

theorem mass_lower (ok : M.Valid x) (le : R ≤ M.holes.card) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) [Nonempty ↥X] (policy : Policy x X Q (time w)) :
    Mixing.forecast x (policy.rate (moment 256 w) (Scale.load 5 w Q) (ratio 5 w))
       (Few.steps M.holes.card w) M ≤ mass M R policy := by
  let valid := fun N : Matching I G => N.Valid x ∧ N.used=M.used
  have law := Support.Moment.forecast ok (Few.steps M.holes.card w)
    (valid:=valid) (p:=fun _ => 1) (eval:=fun N u => u N)
    (fun N a same => Support.Moment.point ⟨a,same⟩)
  apply law.mono
  rintro N ⟨a,same⟩
  have count : N.holes.card = M.holes.card := by
    rw [a.card_holes,same,ok.card_holes]
  rw [play_at a (by rwa [count]) (by rwa [same] : Disjoint N.used X) (by rwa [count])]
  exact play_mass _ _ _ _ _

end ModularGame.Operational.Early
