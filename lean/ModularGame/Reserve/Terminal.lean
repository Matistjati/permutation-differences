import ModularGame.Long.Charged
import ModularGame.Reserve.Arrival

/-!
# Continuations at the terminal state of a capped run

The probability of reaching a state, the cost of the run and the law
of the state at termination all use the same tree. A terminal test
counts zero on timeout. A test may depend on the complete phase state.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve

open Support Long

section Moments
variable {A B : Type*} {P : A → Prop} {R : B → Prop}
  {K H : (A → ℝ) → ℝ} {p q b : ℝ} {f : A → (B → ℝ) → ℝ}

theorem bind_law {g : A → ℝ} (h : Moment P p K) (laws : ∀ a, P a → Moment R (g a) (f a)) :
    Moment R (K g) (fun u => K (fun a => f a u)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c
    exact (equal_on h (v:=fun a => c*g a) (fun a ha =>
      ((laws a ha).constant c).trans (mul_comm _ _))).trans
        ((h.scale c g).trans (mul_comm _ _))
  · intro u v le
    exact h.mono (fun a ha => (laws a ha).mono le)
  · intro u v
    exact (equal_on h (fun a ha => (laws a ha).plus u v)).trans
      (h.plus (fun a => f a u) (fun a => f a v))
  · intro c u
    exact (equal_on h (fun a ha => (laws a ha).scale c u)).trans
      (h.scale c (fun a => f a u))
  · intro u v lim
    exact h.tends (u:=fun t a => f a (u t)) (v:=fun a => f a v)
      (fun a ha => (laws a ha).tends lim)

theorem add_law (h : Moment P p K) (j : Moment P q H) :
    Moment P (p+q) (fun u => K u+H u) := by
  refine ⟨?_,fun le => add_le_add (h.mono le) (j.mono le),?_,?_,?_⟩
  · intro c; rw [h.constant,j.constant,add_mul]
  · intro u v; rw [h.plus,j.plus]; ring
  · intro c u; rw [h.scale,j.scale,mul_add]
  · intro u v lim; exact (h.tends lim).add (j.tends lim)

theorem weight_law (h : Moment P p K) (nn : 0 ≤ b) :
    Moment P (b*p) (fun u => b*K u) := by
  refine ⟨?_,fun le => mul_le_mul_of_nonneg_left (h.mono le) nn,?_,?_,?_⟩
  · intro c; rw [h.constant,mul_assoc]
  · intro u v; rw [h.plus,mul_add]
  · intro c u; rw [h.scale,mul_left_comm]
  · intro u v lim; exact (h.tends lim).const_mul b

end Moments

namespace Policy
variable {S A : Type*} {P : Policy S A} {s : S} {k : ℕ} {p c : ℝ} {fee : S → ℝ}
  {K : (S → ℝ) → ℝ}

inductive Terminal (P : Policy S A) (fee : S → ℝ) : S → ℕ → ℝ → ℝ → ((S → ℝ) → ℝ) → Prop
  | finish {s : S} {k : ℕ} (valid : P.ready s k) (last : P.done s) : Terminal P fee s k 1 0 (fun u => u s)
  | timeout {s : S} (valid : P.ready s 0) (active : ¬P.done s) : Terminal P fee s 0 0 0 (fun _ => 0)
  | more {s : S} {k : ℕ} {R : A → Prop} (trial : Spin R) (valid : P.ready s (k+1)) (active : ¬P.done s)
      (can : P.offer s R trial) (lower : P.good → 1/64 ≤ trial.mass)
      {b r : ℝ} {a d : A → ℝ} {next : A → S}
      {K : (S → ℝ) → ℝ} {L : A → (S → ℝ) → ℝ}
      (retry : Terminal P fee s k b r K)
      (move : ∀ u, R u → P.Next s k u (next u))
      (branches : ∀ u, R u → Terminal P fee (next u) k (a u) (d u) (L u)) :
      Terminal P fee s (k+1) ((1-trial.mass)*b + trial.next a)
        (fee s + (1-trial.mass)*r + trial.next d)
        (fun v => (1-trial.mass)*K v + trial.next (fun u => L u v))

theorem Terminal.charged (h : P.Terminal fee s k p c K) : P.Charged fee s k p c := by
  induction h with
  | finish ready done => exact .finish ready done
  | timeout ready active => exact .timeout ready active
  | more t valid active can lower _ move _ re child =>
    exact .more t valid active can lower re move child

theorem Charged.terminal (h : P.Charged fee s k p c) : ∃ K, P.Terminal fee s k p c K := by
  classical
  induction h with
  | finish ready done => exact ⟨_,.finish ready done⟩
  | timeout ready active => exact ⟨_,.timeout ready active⟩
  | more t valid active can lower _ move _ re child =>
    obtain ⟨K,retry⟩ := re
    choose! L branches using child
    exact ⟨_,.more t valid active can lower retry move branches⟩

theorem Terminal.law [Finite A] (h : P.Terminal fee s k p c K) :
    Moment (P.Route s k) p K := by
  induction h with
  | finish ready done => exact Moment.point (.finish ready done)
  | timeout => exact Moment.zero _
  | @more s k R t _ _ can _ b r a d next K L _ move _ re child =>
    apply add_law
    · rcases t.le.eq_or_lt with one|less
      · simp only [one,sub_self,zero_mul]
        exact Moment.zero _
      exact weight_law (re.weaken (fun _ path => .rejected t can less path))
        (sub_nonneg.mpr t.le)
    exact bind_law (restrict_positive t.moment) (g:=a) (f:=L) (fun u hu =>
      (child u hu.1).weaken (fun _ path => .accepted t can u hu.2 (move u hu.1) path))

end Policy
end ModularGame.Reserve
