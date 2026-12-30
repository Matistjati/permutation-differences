import ModularGame.Reserve.Run

/-!
# Expected charges in capped adaptive policies

The recurrence uses the same successful-outcome law as the one
that supplies the terminal probability. At a rejected trial the
remainder starts again at the original state with one less attempt.
The immediate expected fee may depend on the state.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve.Policy
open Long

variable {S A : Type*} {P : Policy S A} {s : S} {k : ℕ} {p c B : ℝ} {fee : S → ℝ}

inductive Charged (P : Policy S A) (fee : S → ℝ) : S → ℕ → ℝ → ℝ → Prop
  | finish {s : S} {k : ℕ} (valid : P.ready s k) (last : P.done s) : Charged P fee s k 1 0
  | timeout {s : S} (valid : P.ready s 0) (active : ¬P.done s) : Charged P fee s 0 0 0
  | more {s : S} {k : ℕ} {R : A → Prop} (trial : Spin R) (valid : P.ready s (k+1)) (active : ¬P.done s)
      (can : P.offer s R trial) (lower : P.good → 1/64 ≤ trial.mass)
      {b r : ℝ} {a d : A → ℝ} {next : A → S}
      (retry : Charged P fee s k b r)
      (move : ∀ u, R u → P.Next s k u (next u))
      (branches : ∀ u, R u → Charged P fee (next u) k (a u) (d u)) :
      Charged P fee s (k+1) ((1-trial.mass)*b + trial.next a)
        (fee s + (1-trial.mass)*r + trial.next d)

theorem Charged.run (h : P.Charged fee s k p c) : P.Run s k p := by
  induction h with
  | finish ok last => exact .finish ok last
  | timeout ok active => exact .timeout ok active
  | more trial valid active can lower _ move _ retry branches =>
    exact .more trial valid active can lower retry move branches

theorem Run.charged (h : P.Run s k p) (fee : S → ℝ) : ∃ c, P.Charged fee s k p c := by
  induction h with
  | finish ok last => exact ⟨_,.finish ok last⟩
  | timeout ok active => exact ⟨_,.timeout ok active⟩
  | @more s k R t valid active can lower b a next _ step _ retry child =>
    obtain ⟨r,re⟩ := retry
    have line (u : A) : ∃ c, R u → P.Charged fee (next u) k (a u) c := by
      by_cases good : R u
      · obtain ⟨v,hv⟩ := child u good
        exact ⟨v,fun _ => hv⟩
      exact ⟨0,fun h => (good h).elim⟩
    choose d branches using line
    exact ⟨_,.more t valid active can lower re step branches⟩

theorem Charged.bound (h : P.Charged fee s k p c) (nn : 0 ≤ B)
    (pay : ∀ s R t, P.offer s R t → 0 ≤ fee s ∧ fee s ≤ B) :
    0 ≤ c ∧ c ≤ k*B := by
  induction h with
  | finish => exact ⟨le_rfl,by positivity⟩
  | timeout => simp
  | @more s k R t _ _ can _ b r a d next _ _ _ retry child =>
    have pos := sub_nonneg.mpr t.le
    have lo : t.next (fun _ => 0) ≤ t.next d := t.moment.mono fun u h => (child u h).1
    have hi : t.next d ≤ t.next (fun _ => k*B) := t.moment.mono fun u h => (child u h).2
    rw [t.moment.constant,mul_zero] at lo
    rw [t.moment.constant] at hi
    obtain ⟨fp,fb⟩ := pay s R t can
    refine ⟨add_nonneg (add_nonneg fp (mul_nonneg pos retry.1)) lo,?_⟩
    rw [Nat.cast_succ]
    linarith only [hi,mul_le_mul_of_nonneg_left retry.2 pos,fb]

end ModularGame.Reserve.Policy
