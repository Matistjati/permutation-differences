import ModularGame.Template.Pool
import ModularGame.Template.Trials
import ModularGame.Template.Reset

/-!
# One whole round

First fill the pool, then randomize unused destinations, then
run the adaptive trials. There is no acceptance test for the
randomization. Even on a bad draw the trial rules remain valid,
and the stopped debt cannot increase.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {X : Finset G} {l : Law (State G)}

def Scales.attempt {n : ℕ} (C : Scales n) := 16*n*C.w + C.quote C.D
def Scales.round {n : ℕ} (C : Scales n) := 8*n + C.attempt

def Attempt (P : Problem G) (M : State G) (X : Finset G) (l : Law (State G)) :=
  ∃ k : State G → Law (State G), l = (reset P M).bind k ∧
    ∀ N, (reset P M).reaches N → Trials P X P.D N (k N)

theorem attempt (q : Ready P M X) : ∃ l, Attempt P M X l := by
  have branch (N : State G) :
      ∃ c, (reset P M).reaches N → Trials P X P.D N c := by
    by_cases h : (reset P M).reaches N
    · obtain ⟨l,hl⟩ := trials (reset_valid q h).1 P.D
      exact ⟨l,fun _ => hl⟩
    exact ⟨.atom N,fun hn => (h hn).elim⟩
  choose k run using branch
  exact ⟨_,k,rfl,run⟩

structure Estimate (P : Problem G) (M : State G) (l : Law (State G)) (c : ℕ) : Prop where
  valid : ∀ N, l.reaches N → Within P N ∧ N.error P.g ≤ M.error P.g
  work : l.cost ≤ c
  progress : (P.D:ℝ)*bal P M ≤ 2*P.cushion*(bal P M-l.mean (bal P))

theorem Attempt.estimate (q : Ready P M X) (op : Attempt P M X l) :
    Estimate P M l P.attempt := by
  obtain ⟨k,rfl,run⟩ := op
  let r := reset P M
  have estimate (N : State G) (h : r.reaches N) := (run N h).estimate
    (reset_valid q h).1 le_rfl
  have valid (T : State G) (h : (r.bind k).reaches T) :
      Within P T ∧ T.error P.g ≤ M.error P.g := by
    obtain ⟨N,hN,hT⟩ := (Law.reaches_bind _ _ _).mp h
    obtain ⟨ok,le⟩ := (estimate N hN).valid T hT
    exact ⟨ok,le.trans_eq (reset_valid q hN).2⟩
  refine ⟨valid,?_,?_⟩
  · rw [Law.cost_bind]
    apply (add_le_add (reset_cost q.ok) (r.upper fun N h => (estimate N h).work)).trans
    unfold Scales.attempt
    push_cast
    exact le_rfl
  let good (N : State G) := Prepared (unused N) X P.W
  have bound (N : State G) (h : r.reaches N) :
      (P.D:ℝ)*bal P M * (if good N then 1 else 0) ≤
      P.cushion*(bal P M - (k N).mean (bal P)) := by
    have same : bal P N = bal P M := by rw [bal,due,(reset_valid q h).2]; rfl
    split
    next hg =>
      rw [mul_one,← same]
      exact (estimate N h).earn hg
    rw [mul_zero]
    have low := (k N).upper (f:=bal P) fun T ht =>
      bal_mono (((estimate N h).valid T ht).2.trans_eq (reset_valid q h).2)
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr low)
  have both := r.mono bound
  rw [Law.scale,Law.scale,Law.sub,Law.mean_const] at both
  change _ ≤ 2*P.cushion*(bal P M-(r.bind k).mean (bal P))
  rw [Law.mean_bind]
  have low := mul_le_mul_of_nonneg_left (show 1/2 ≤ r.prob good from reset_success q)
    (show 0 ≤ (P.D:ℝ)*bal P M from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold Law.prob at low
  linarith only [low,both]

def Round (P : Problem G) (M : State G) (l : Law (State G)) :=
  ∃ (l₀ : Law (Pair G)) (k : Pair G → Law (State G)), Pool P M l₀ ∧ l = l₀.bind k ∧
    ∀ u, l₀.reaches u → Attempt P u.1 u.2 (k u)

theorem round (ok : Within P M) : ∃ l, Round P M l := by
  obtain ⟨l,f⟩ := pool ok
  have branch (u : Pair G) : ∃ c, l.reaches u → Attempt P u.1 u.2 c := by
    by_cases h : l.reaches u
    · obtain ⟨c,hc⟩ := attempt ((pool_bound ok f).1 u h).1
      exact ⟨c,fun _ => hc⟩
    exact ⟨.atom M,fun hu => (h hu).elim⟩
  choose k run using branch
  exact ⟨_,l,k,f,rfl,run⟩

theorem Round.estimate (ok : Within P M) (op : Round P M l) :
    Estimate P M l P.round := by
  obtain ⟨r,k,f,rfl,run⟩ := op
  obtain ⟨ready,cost⟩ := pool_bound ok f
  have estimate (u : Pair G) (h : r.reaches u) := (run u h).estimate (ready u h).1
  refine ⟨?_,?_,?_⟩
  · intro N h
    obtain ⟨u,hu,hN⟩ := (Law.reaches_bind _ _ _).mp h
    obtain ⟨good,le⟩ := (estimate u hu).valid N hN
    exact ⟨good,le.trans_eq (ready u hu).2⟩
  · rw [Law.cost_bind]
    apply (add_le_add cost (r.upper fun u h => (estimate u h).work)).trans
    unfold Scales.round
    push_cast
    exact le_rfl
  have each (u : Pair G) (h : r.reaches u) :
      (P.D:ℝ)*bal P M ≤ 2*P.cushion*(bal P M - (k u).mean (bal P)) := by
    have same : bal P u.1 = bal P M := by rw [bal,due,(ready u h).2]; rfl
    rw [← same]
    exact (estimate u h).progress
  have avg := r.lower each
  rw [Law.scale,Law.sub,Law.mean_const] at avg
  rw [Law.mean_bind]
  exact avg

end ModularGame.Template
