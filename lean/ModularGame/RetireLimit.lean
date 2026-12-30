import ModularGame.IteratedRetry
import ModularGame.RetireExpectation

/-!
# The truncated retirement process

Allow at most t uniform samples per exchange. On running out of
samples, stop with the current charge and count no success. The
first function in Limited gives the mean cost at each truncation
and the second gives the probability of finishing all corrections.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Retire
open Few Mixing

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G] [DecidableEq I]
  {x : I → G} {U : Finset I} {M : Matching I G} {H w : ℕ} {c : ℝ} {cost done : ℕ → ℝ}

inductive Limited (x : I → G) (U : Finset I) :
    Matching I G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | done {M : Matching I G} (clean : excess x U M.used = 0) :
      Limited x U M 0 (fun _ => 0) (fun _ => 1)
  | next {M : Matching I G} {j : I} {f : G → G → G}
      {N : G × G → Matching I G} {c : G × G → ℝ} {cost done : G × G → ℕ → ℝ}
      (req : Request x U M j f)
      (step : ∀ p ∈ choices x U M j f, Child x U M (N p) j f p)
      (children : ∀ p ∈ choices x U M j f, Limited x U (N p) (c p) (cost p) (done p)) :
      Limited x U M
        (Retry.mean (events M) (choices x U M j f) 1
          (fun p => Trade.charge M x p + c p))
        (fun t => Retry.truncate (events M) (choices x U M j f) 1
          (fun p => Trade.charge M x p + cost p t) t)
        (fun t => Retry.truncate (events M) (choices x U M j f) 0 (fun p => done p t) t)

theorem Plan.limited (plan : Plan x U M c) :
    ∃ cost done, Limited x U M c cost done := by
  induction plan with
  | done clean => exact ⟨_,_,.done clean⟩
  | @next M j f N c req step _ ih =>
    have child : ∀ p, ∃ d r, p ∈ choices x U M j f → Limited x U (N p) (c p) d r := by
      intro p
      by_cases hp : p ∈ choices x U M j f
      · obtain ⟨d,r,h⟩ := ih p hp
        exact ⟨d,r,fun _ => h⟩
      exact ⟨fun _ => 0,fun _ => 0,fun h => (hp h).elim⟩
    choose d r h using child
    exact ⟨_,_,.next req step h⟩

theorem Limited.tends (run : Limited x U M c cost done)
    (ok : M.Valid x) (mp : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) :
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) := by
  induction run with
  | done _ => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | @next M j f N c cost done req step _ ih =>
    have results (p : G × G) (hp : p ∈ choices x U M j f) :
        Tendsto (cost p) atTop (nhds (c p)) ∧ Tendsto (done p) atTop (nhds 1) := by
      obtain ⟨keep,_,one,_⟩ := (step p hp).result req bound
      have same : (N p).holes.card = M.holes.card := by
        rw [one.valid.card_holes,one.same,ok.card_holes]
      exact ih p hp one.valid (by rwa [same]) keep
    have pos := req.pos ok mp bound
    have sub : choices x U M j f ⊆ events M := filter_subset _ _
    exact ⟨Retry.iterated_limit sub pos 1
        (c:=fun p t => Trade.charge M x p + cost p t)
        (fun p hp => (results p hp).1.const_add _),
      Retry.iterated_success sub pos (c:=done) (fun p hp => (results p hp).2)⟩

theorem retirement_limit (size : U.card = Fintype.card G) (ok : M.Valid x)
    (mp : 0 < M.holes.card) (bound : Bounded x U M.used (Fintype.card G) H)
    (big : Fintype.card G < 2^w) (wp : 0 < w) :
    ∃ c cost done, Limited x U M c cost done ∧
      Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
      c * M.holes.card ≤ 2*(↑(Fintype.card G*H:ℕ):ℝ)*w := by
  obtain ⟨c,plan,work⟩ := expectation size ok mp bound big wp
  obtain ⟨cost,done,run⟩ := plan.limited
  obtain ⟨a,b⟩ := run.tends ok mp bound
  exact ⟨c,cost,done,run,a,b,work⟩

end ModularGame.Retire
