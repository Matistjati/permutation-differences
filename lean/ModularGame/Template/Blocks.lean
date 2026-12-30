import ModularGame.Template.Round

/-!
# Harmonic credit and finite restart blocks

A live round costs one unit of harmonic credit in expectation.
After a fixed number of rounds the probability of still being live
is at most one half, without any independence assumptions inside
the block.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {l : Law (State G)} {t c : ℕ}

def fund (P : Problem G) (M : State G) := Few.credit P.charge (due P M)

theorem fund_nonneg (P : Problem G) (M : State G) : 0 ≤ fund P M := by
  unfold fund Few.credit
  exact sum_nonneg fun _ _ => by positivity

theorem fund_le (P : Problem G) (M : State G) : fund P M ≤ 2*(P.charge:ℝ)*P.w := by
  have le : due P M ≤ M.error P.g := by unfold due; split <;> omega
  exact Few.credit_bound P.logPos (le.trans ((M.error_bound P.g).trans P.big.le)) _

theorem Estimate.shrink (e : Estimate P M l c) :
    bal P M ≤ P.charge*(bal P M-l.mean (bal P)) := by
  have dp : 0 < (P.D:ℝ) := Nat.cast_pos.mpr P.dp
  apply le_of_mul_le_mul_left _ dp
  have h := e.progress
  have pos : 0 ≤ bal P M := Nat.cast_nonneg _
  have ok := mul_nonneg dp.le pos
  unfold Scales.cushion Scales.factor at h
  unfold Scales.charge
  push_cast at h ⊢
  linarith only [h,ok]

theorem Estimate.unit (e : Estimate P M l c) (live : P.L < M.error P.g) :
    1+l.mean (fund P) ≤ fund P M := by
  let a := (P.charge:ℝ)/bal P M
  have each (N : State G) (h : l.reaches N) :
      a*(bal P M-bal P N) + fund P N ≤ fund P M := by
    have le := due_mono (e.valid N h).2
    rw [bal,bal,← Nat.cast_sub le]
    exact fractional P.charge le
  have bound := l.upper each
  rw [Law.add,Law.scale,Law.sub,Law.mean_const] at bound
  have pos : 0 < bal P M := by
    unfold bal
    rw [due_live live]
    exact Nat.cast_pos.mpr (P.positive.trans live)
  have pay : 1 ≤ a*(bal P M-l.mean (bal P)) := by
    unfold a
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,one_mul]
    exact e.shrink
  exact (add_le_add pay le_rfl).trans bound

def finished (P : Problem G) (M : State G) := M.error P.g ≤ P.L

inductive Rounds (P : Problem G) : ℕ → State G → Law (State G) → Prop
  | none (M : State G) : Rounds P 0 M (.atom M)
  | done {t : ℕ} {M : State G} (stop : finished P M) : Rounds P t M (.atom M)
  | more {t : ℕ} {M : State G} {r : Law (State G)} {k : State G → Law (State G)}
      (live : P.L < M.error P.g) (step : Round P M r)
      (next : ∀ N, r.reaches N → Rounds P t N (k N)) : Rounds P (t+1) M (r.bind k)

theorem rounds (ok : Within P M) (t : ℕ) : ∃ l, Rounds P t M l := by
  induction t generalizing M with
  | zero => exact ⟨_,.none M⟩
  | succ t ih =>
    rcases le_or_gt (M.error P.g) P.L with stop|live
    · exact ⟨_,.done stop⟩
    obtain ⟨r,step⟩ := round ok
    have branch (N : State G) : ∃ k, r.reaches N → Rounds P t N k := by
      by_cases h : r.reaches N
      · obtain ⟨k,hk⟩ := ih ((step.estimate ok).valid N h).1
        exact ⟨k,fun _ => hk⟩
      exact ⟨.atom N,fun hn => (h hn).elim⟩
    choose k tail using branch
    exact ⟨_,.more live step tail⟩

def unfinished (P : Problem G) (M : State G) := ¬finished P M

structure Average (P : Problem G) (M : State G) (t : ℕ) (l : Law (State G)) : Prop where
  valid : ∀ N, l.reaches N → Within P N
  work : l.cost ≤ (t:ℝ)*P.round
  tail : (t:ℝ)*l.prob (unfinished P) ≤ fund P M

theorem Rounds.average (ok : Within P M) (run : Rounds P t M l) :
    Average P M t l := by
  induction run with
  | none M =>
    exact ⟨by rintro N (rfl : N=M); exact ok,by simp [Law.cost],
      by simpa only [Nat.cast_zero,zero_mul] using fund_nonneg P M⟩
  | @done t M stop =>
    refine ⟨by rintro N (rfl : N=M); exact ok, by rw [Law.cost]; positivity,?_⟩
    simpa only [Law.prob,Law.mean,unfinished,stop,not_true_eq_false,ite_false,mul_zero]
      using fund_nonneg P M
  | @more t M r k live step next ih =>
    have e := step.estimate ok
    have child (N : State G) (h : r.reaches N) := ih N h (e.valid N h).1
    refine ⟨?_,?_,?_⟩
    · intro T h
      obtain ⟨N,hN,hT⟩ := (Law.reaches_bind _ _ _).mp h
      exact (child N hN).valid T hT
    · rw [Law.cost_bind]
      apply (add_le_add e.work (r.upper fun N h => (child N h).work)).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    have low := r.mono fun N h => (child N h).tail
    rw [Law.scale] at low
    have eq : (r.bind k).prob (unfinished P) = r.mean (fun N => (k N).prob (unfinished P)) := by
      simp only [Law.prob,Law.mean_bind]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [← eq] at low
    exact (add_le_add low ((r.bind k).prob_le _)).trans (by rw [add_comm]; exact e.unit live)

namespace Scales
variable {n : ℕ} (C : Scales n)
def rounds := 4*C.charge*C.w
def budget := C.rounds*C.round

theorem chargePos : 0 < C.charge := by
  have := C.positive
  have := C.logPos
  have pos : 0 < C.reserve := by unfold reserve; omega
  unfold charge
  positivity
end Scales

abbrev BlockRun (P : Problem G) (M : State G) := Rounds P P.rounds M

theorem BlockRun.success (ok : Within P M) (run : BlockRun P M l) :
    1/2 ≤ l.prob (finished P) := by
  have bound := (run.average ok).tail.trans (fund_le P M)
  have pos : (0:ℝ) < P.charge*P.w := by exact_mod_cast Nat.mul_pos P.chargePos P.logPos
  have high : l.prob (unfinished P) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ pos
    unfold Scales.rounds at bound
    push_cast at bound
    linarith only [bound]
  have sum : l.prob (unfinished P) + l.prob (finished P) = 1 := by
    rw [Law.prob,Law.prob,← Law.add]
    have eq (N : State G) :
        (if unfinished P N then (1:ℝ) else 0) + (if finished P N then 1 else 0) = 1 := by
      by_cases h : finished P N <;> simp [unfinished,h]
    simp only [eq,Law.mean_const]
  linarith

end ModularGame.Template
