import ModularGame.Support.Outcome

/-!
# Lifting the walk success law to actual successor matchings

A continuation is evaluated after the chosen batch has modified
the matching. The hierarchy of finite averages uses the same
success tests as the scalar probability estimate.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Support
open Samples Scale Virtual

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Nonempty I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m w Q B R : ℕ} {a : Law I G} {c : ℝ} {σ : Equiv.Perm G}

def scored (M : Matching I G) (x : I → G) (X : Finset I) (w Q R : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X Q (time w))
    (p : G → Offer I G) (u : Matching I G → ℝ) :=
  if Candidates M x X Q (time w) (moment 256 w) (load 5 w Q) σ h z p then
    let E := surviving σ (values x X) h z
    (∑ q ∈ E ×ˢ M.holes, ordered M x X w Q R h p E (q.1+q.2) u) / (E.card*M.holes.card:ℝ)
  else 0

theorem scored_moment (ok : M.Valid x) (mp : 0 < M.holes.card) (le : R ≤ M.holes.card)
    (h : G) (z : Experiment M x X Q (time w)) (p : G → Offer I G) :
    Moment (Reached x M.holes.card w Q R)
      (score M x X Q (time w) (moment 256 w) (load 5 w Q) (ratio 5 w) σ h z p)
      (scored M x X w Q R σ h z p) := by
  unfold scored
  let E := surviving σ (values x X) h z
  by_cases cand : Candidates M x X Q (time w) (moment 256 w) (load 5 w Q) σ h z p
  · simp only [score,cand,ite_true,packRate]
    apply Moment.div (a:=E.card*M.holes.card) _ (by positivity)
    exact Moment.sum (E ×ˢ M.holes)
      (p:=fun q => orderRate E M.holes (markedHoles M x h p) (conflicts M p E) (ratio 5 w) (q.1+q.2))
      (eval:=fun q => ordered M x X w Q R h p E (q.1+q.2))
      (fun _ _ => ordered_moment ok mp le cand _)
  simp only [score,cand,ite_false]
  exact Moment.zero _

def turn (M : Matching I G) (x : I → G) (X : Finset I) (w Q R : ℕ)
    (policy : Policy x X Q (time w)) (u : Matching I G → ℝ) :=
  avg fun h => avg fun z : Experiment M x X Q (time w) =>
    scored M x X w Q R (policy.complete M) h z (policy.propose M h z) u

theorem turn_moment (ok : M.Valid x) (mp : 0 < M.holes.card) (le : R ≤ M.holes.card) (policy : Policy x X Q (time w)) :
    Moment (Reached x M.holes.card w Q R)
      (policy.rate (moment 256 w) (load 5 w Q) (ratio 5 w) M)
      (turn M x X w Q R policy) := by
  let val h (z : Experiment M x X Q (time w)) := score M x X Q (time w)
    (moment 256 w) (load 5 w Q) (ratio 5 w) (policy.complete M) h z (policy.propose M h z)
  let law h (z : Experiment M x X Q (time w)) := scored M x X w Q R
    (policy.complete M) h z (policy.propose M h z)
  exact Moment.avg (p:=fun h => avg (val h)) (eval:=fun h u => avg (fun z => law h z u))
    fun h => Moment.avg (p:=val h) (eval:=law h)
      (fun z => scored_moment ok mp le h z (policy.propose M h z))

def phase (M : Matching I G) (x : I → G) (X : Finset I) (w Q R : ℕ)
    (policy : Policy x X Q (time w)) (u : Matching I G → ℝ) :=
  Mixing.forecast x (fun N => turn N x X w Q R policy u) (Few.steps M.holes.card w) M

theorem phase_moment (ok : M.Valid x) (mp : 0 < M.holes.card) (le : R ≤ M.holes.card) (policy : Policy x X Q (time w)) :
    Moment (Reached x M.holes.card w Q R)
      (Mixing.forecast x (policy.rate (moment 256 w) (load 5 w Q) (ratio 5 w))
        (Few.steps M.holes.card w) M)
      (phase M x X w Q R policy) := by
  unfold phase
  apply Moment.forecast ok (Few.steps M.holes.card w) (eval:=fun N => turn N x X w Q R policy)
  intro N valid same
  have count : N.holes.card = M.holes.card := by
    rw [valid.card_holes,same,ok.card_holes]
  rw [← count]
  exact turn_moment valid (by rwa [count]) (by rwa [count]) policy

def continuation (x : I → G) (w Q R : ℕ) (policy : ∀ T, Policy x T Q (time w)) (a : Law I G)
    (u : Matching I G → ℝ) := a (fun N T => phase N x T w Q R (policy T) u)

theorem Moment.weaken {A : Type*} {P P' : A → Prop} {p : ℝ} {K : (A → ℝ) → ℝ}
    (h : Moment P p K) (le : ∀ a, P a → P' a) : Moment P' p K :=
  ⟨h.constant,fun m => h.mono (fun a ha => m a (le a ha)),h.plus,h.scale,
    fun m => h.tends (fun a ha => m a (le a ha))⟩

theorem Acquisition.next (run : Acquisition x Z m M (m/4) a c)
    (mp : 0 < m) (le : R ≤ m) (policy : ∀ T, Policy x T Q (time w)) :
    Moment (Reached x m w Q R) (a (result x w 5 Q 1 policy))
      (Support.continuation x w Q R policy a) := by
  unfold Support.continuation
  apply run.tree.bind (eval:=fun N T => phase N x T w Q R (policy T))
  intro N T held _
  have e := phase_moment held.ok (by rw [held.holes]; exact mp) (by rwa [held.holes] : R ≤ N.holes.card)
    (policy T)
  rw [held.holes] at e
  exact (show Moment (Reached x m w Q R)
      (Mixing.forecast x ((policy T).rate (moment 256 w) (load 5 w Q) (ratio 5 w))
        (Few.steps N.holes.card w) N)
      (phase N x T w Q R (policy T)) by rwa [held.holes])

theorem Acquisition.continuation (run : Acquisition x Z m M (m/4) a c)
    (b : Dense (Fintype.card G) m Z.card w)
    (policy : ∀ T, Policy x T (Fintype.card G/m) (time w)) :
    Moment (Progress x m w) (a (result x w 5 (Fintype.card G/m) 1 policy))
      (Support.continuation x w (Fintype.card G/m) 1 policy a) :=
  (run.next b.range.mp (R:=1) b.range.mp policy).weaken (fun _ h => h.progress b)

end ModularGame.Support
