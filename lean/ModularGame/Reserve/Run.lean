import ModularGame.Long.Outcome
import ModularGame.Support.Distribution
import ModularGame.Harmonic

/-!
# A finite run with adaptive trials and a hard stopping time

A failed trial restores the old state. For successful trials the
unnormalised transition operator, including the probability of
success, is the one supplied by the actual trial. The terminal success
probability is defined by this recursion even on a bad initial sample.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Long Support

structure Policy (S A : Type*) where
  ready : S → ℕ → Prop
  done : S → Prop
  bank : S → ℝ
  nn : ∀ s, 0 ≤ bank s
  good : Prop
  offer : S → (R : A → Prop) → Spin R → Prop
  step : S → A → S → Prop

namespace Policy
variable {S A : Type*} {P : Policy S A} {s : S} {k : ℕ} {p : ℝ}

def Next (P : Policy S A) (s : S) (k : ℕ) (u : A) (t : S) :=
  P.step s u t ∧ P.ready t k ∧ 1 + P.bank t ≤ P.bank s

def Available (P : Policy S A) :=
  ∀ s k, P.ready s (k+1) → ¬P.done s →
    ∃ (R : A → Prop) (trial : Spin R), P.offer s R trial ∧
      (P.good → 1/64 ≤ trial.mass) ∧ P.ready s k ∧
      ∀ u, R u → ∃ t, P.Next s k u t

inductive Run (P : Policy S A) : S → ℕ → ℝ → Prop
  | finish {s : S} {k : ℕ} (valid : P.ready s k) (last : P.done s) : Run P s k 1
  | timeout {s : S} (valid : P.ready s 0) (active : ¬P.done s) : Run P s 0 0
  | more {s : S} {k : ℕ} {R : A → Prop} (trial : Spin R) (valid : P.ready s (k+1)) (active : ¬P.done s)
      (can : P.offer s R trial) (lower : P.good → 1/64 ≤ trial.mass)
      {b : ℝ} {a : A → ℝ} {next : A → S}
      (retry : Run P s k b)
      (move : ∀ u, R u → P.Next s k u (next u))
      (branches : ∀ u, R u → Run P (next u) k (a u)) :
      Run P s (k+1) ((1-trial.mass)*b + trial.next a)

theorem run (can : P.Available) (initial : P.ready s k) :
    ∃ p, P.Run s k p := by
  classical
  induction k generalizing s with
  | zero =>
    by_cases h : P.done s
    · exact ⟨_,.finish initial h⟩
    exact ⟨_,.timeout initial h⟩
  | succ k ih =>
    by_cases endpt : P.done s
    · exact ⟨_,.finish initial endpt⟩
    obtain ⟨R,t,play,lower,back,next⟩ := can s k initial endpt
    obtain ⟨b,hb⟩ := ih back
    have step (u : A) : ∃ c v, R u → P.Next s k u v ∧ P.Run v k c := by
      by_cases good : R u
      · obtain ⟨v,hv⟩ := next u good
        obtain ⟨c,hc⟩ := ih hv.2.1
        exact ⟨c,v,fun _ => ⟨hv,hc⟩⟩
      exact ⟨0,s,fun h => (good h).elim⟩
    choose a v ha using step
    exact ⟨_,.more t initial endpt play lower hb (fun u h => (ha u h).1) (fun u h => (ha u h).2)⟩

theorem Run.bounds (r : P.Run s k p) :
    0 ≤ p ∧ p ≤ 1 ∧ (P.good → k*(1-p) ≤ 64*P.bank s) := by
  induction r with
  | @finish s k _ _ =>
    have nn := P.nn s
    exact ⟨le_of_lt zero_lt_one,le_rfl,fun _ => by simp; positivity⟩
  | @timeout s _ _ =>
    have nn := P.nn s
    exact ⟨le_rfl,le_of_lt zero_lt_one,fun _ => by simp; positivity⟩
  | @more s k R t _ _ _ lower b a next _ step _ retry child =>
    have z : 0 ≤ t.next a := by
      have low : t.next (fun _ => 0) ≤ t.next a := t.moment.mono fun u h => (child u h).1
      rwa [t.moment.constant,mul_zero] at low
    have one : t.next a ≤ t.mass := by
      have hi : t.next a ≤ t.next (fun _ => 1) := t.moment.mono fun u h => (child u h).2.1
      rwa [t.moment.constant,mul_one] at hi
    have nonneg := sub_nonneg.mpr t.le
    have nn := add_nonneg (mul_nonneg nonneg retry.1) z
    refine ⟨nn,?_,?_⟩
    · linarith only [one,mul_le_mul_of_nonneg_left retry.2.1 nonneg]
    intro good
    have lim : t.next (fun u => (k:ℝ)*(1 + -1*a u)) ≤ t.next (fun _ => 64*(P.bank s-1)) := by
      apply t.moment.mono
      intro u h
      linarith only [(child u h).2.2 good,(step u h).2.2]
    rw [t.moment.scale,t.moment.plus,t.moment.scale,t.moment.constant,t.moment.constant] at lim
    rw [Nat.cast_succ]
    linarith only [lim,nn,mul_le_mul_of_nonneg_left (retry.2.2 good) nonneg,lower good]

/-- Only outcomes of strictly positive mass are used in a trace. -/
inductive Route (P : Policy S A) : S → ℕ → S → Prop
  | finish {s : S} {k : ℕ} (valid : P.ready s k) (last : P.done s) : Route P s k s
  | rejected {s z : S} {k : ℕ} {R : A → Prop} (trial : Spin R)
      (can : P.offer s R trial) (failed : trial.mass < 1)
      (rest : Route P s k z) : Route P s (k+1) z
  | accepted {s t z : S} {k : ℕ} {R : A → Prop} (trial : Spin R)
      (can : P.offer s R trial) (u : A) (pos : 0 < mass trial.next u)
      (move : P.Next s k u t)
      (rest : Route P t k z) : Route P s (k+1) z

theorem Route.result {z : S} (path : P.Route s k z) :
    P.done z ∧ ∃ j ≤ k, P.ready z j := by
  induction path with
  | @finish _ k h e => exact ⟨e,k,le_rfl,h⟩
  | rejected _ _ _ _ ih | accepted _ _ _ _ _ _ ih =>
    obtain ⟨d,j,le,v⟩ := ih
    exact ⟨d,j,le.trans (Nat.le_succ _),v⟩

theorem Run.route [Finite A] (r : P.Run s k p) (pos : 0 < p) :
    ∃ z, P.Route s k z := by
  classical
  let _ := Fintype.ofFinite A
  induction r with
  | finish valid done => exact ⟨_,.finish valid done⟩
  | timeout => exact (lt_irrefl _ pos).elim
  | @more s k R t _ _ can _ b a next _ step _ retry child =>
    rcases lt_or_ge 0 ((1-t.mass)*b) with h|h
    · have lt : t.mass < 1 := by
        exact lt_of_le_of_ne t.le (by intro eq; rw [eq,sub_self,zero_mul] at h; exact lt_irrefl _ h)
      have good : 0 < b := pos_of_mul_pos_right h (sub_nonneg.mpr t.le)
      obtain ⟨z,hz⟩ := retry good
      exact ⟨_,.rejected t can lt hz⟩
    have le : 0 < t.next a := by linarith
    have ex : ∃ u, 0 < mass t.next u ∧ 0 < a u := by
      by_contra! none
      apply le.not_ge
      rw [t.moment.expand]
      apply sum_nonpos
      intro u _
      rcases (t.moment.nonneg u).eq_or_lt with eq|lt
      · rw [← eq,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (none u lt) lt.le
    obtain ⟨u,positive,good⟩ := ex
    have hu := t.moment.supported positive
    obtain ⟨z,hz⟩ := child u hu good
    exact ⟨_,.accepted t can u positive (step u hu) hz⟩

theorem Run.success (r : P.Run s k p) (good : P.good) (kp : 0 < k)
    (room : 128*P.bank s ≤ k) : 1/2 ≤ p := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr kp : 0 < (k:ℝ))
  linarith only [room,r.bounds.2.2 good]

end Policy
end ModularGame.Reserve
