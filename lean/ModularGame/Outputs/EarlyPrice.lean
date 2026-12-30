import ModularGame.Hierarchy.Process
import ModularGame.Support.Process
import ModularGame.Outputs.Partial

/-!
# Nonnegative charges at every retry cutoff

The three process recursions evaluate child charges only on legal
successors. The walk stages also pay for acquiring the first pool,
the random reversals and the packet and reflection allowances.
All these terms are nonnegative, including on rejected trials.
-/
open Finset Filter
noncomputable section
namespace ModularGame

namespace Retry

variable {α : Type*} {E : Finset α} {fee : ℝ} {pay : α → ℝ}

theorem mean_nonneg (Ω : Finset α) (hf : 0 ≤ fee) (hp : ∀ a ∈ E, 0 ≤ pay a) :
    0 ≤ mean Ω E fee pay :=
  div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hf) (sum_nonneg hp))
    (Nat.cast_nonneg _)

theorem truncate_nonneg [DecidableEq α] {Ω : Finset α} (hf : 0 ≤ fee)
    (hp : ∀ a ∈ E, 0 ≤ pay a) (t : ℕ) : 0 ≤ truncate Ω E fee pay t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [truncate]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro a _
    apply add_nonneg hf
    split
    · exact hp a ‹_›
    exact ih

end Retry

theorem Samples.restart_nonneg {p b : ℝ} (hi : p ≤ 1) (pay : 0 ≤ b) (t : ℕ) :
    0 ≤ Samples.restart p b t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_nonneg pay (mul_nonneg (sub_nonneg.mpr hi) ih)

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]

theorem Mixing.cost_nonneg (x : I → G) (j : ℕ) (M : Matching I G) :
    0 ≤ Mixing.cost x j M := by
  induction j generalizing M with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Mixing.cost]
    exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (ih _))
      (Nat.cast_nonneg _)

theorem Samples.charge_nonneg (x : I → G) (M : Matching I G) (Q j w : ℕ) :
    0 ≤ Samples.charge x M Q j w :=
  add_nonneg (add_nonneg (Mixing.cost_nonneg _ _ _) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

variable [DecidableEq I] {x : I → G} {w F L R : ℕ} {M : Matching I G}
  {Z X : Finset I} {c : ℝ} {cost done : ℕ → ℝ} {p b : ℝ}
  {K : (Matching I G → ℝ) → ℝ}

namespace Support

variable {m d : ℕ} {eval : Law I G}

theorem Sampling.cost_nonneg (run : Sampling x Z m M X d eval c) : 0 ≤ c := by
  induction run with
  | done => exact le_rfl
  | next _ _ _ _ ih =>
    exact Retry.mean_nonneg _ zero_le_one fun a ha =>
      add_nonneg (Nat.cast_nonneg _) (ih a ha)

theorem Sampling.work_nonneg (run : Sampling x Z m M X d eval c) (Q w : ℕ) :
    0 ≤ c + eval (work x w Q) := by
  apply add_nonneg run.cost_nonneg
  exact (run.const 0).ge.trans (run.mono (fun _ _ _ _ => Samples.charge_nonneg _ _ _ _ _))

variable [Fintype I]

theorem Stage.fee_nonneg (stage : Stage x M w p b K) : 0 ≤ b := by
  obtain ⟨_,_,_,_,_,_,a,_,rfl,_⟩ := stage
  exact a.tree.work_nonneg _ _

theorem Process.cost_nonneg (run : Process x w M c cost done)
    (size : Fintype.card I = Fintype.card G) (t : ℕ) : 0 ≤ cost t := by
  induction run with
  | finish => exact Nat.cast_nonneg _
  | first _ _ _ _ ih =>
    exact div_nonneg (sum_nonneg fun j hj => add_nonneg (Nat.cast_nonneg _) (ih j hj))
      (Nat.cast_nonneg _)
  | trial range stage _ ih =>
    have rule := stage.contract size range
    exact Samples.restart_nonneg rule.upper
      (add_nonneg stage.fee_nonneg (Reserve.cut_nonnegative rule.rule ih)) t

theorem Process.limit_nonneg (run : Process x w M c cost done)
    (size : Fintype.card I = Fintype.card G) : 0 ≤ c :=
  ge_of_tendsto (run.tends size).1 (Eventually.of_forall (run.cost_nonneg size))

end Support

namespace Partial

theorem Stage.fee_nonneg (stage : Stage x Z M w F R p b K) : 0 ≤ b := by
  obtain ⟨_,_,_,a,_,rfl,_⟩ := stage
  exact a.tree.work_nonneg _ _

variable [Fintype I]

theorem Process.cost_nonneg (run : Process x Z w F L R M c cost done)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) (t : ℕ) :
    0 ≤ cost t := by
  induction run with
  | finish => exact le_rfl
  | first _ _ _ _ _ ih =>
    exact div_nonneg (sum_nonneg fun j hj => add_nonneg (Nat.cast_nonneg _) (ih j hj))
      (Nat.cast_nonneg _)
  | trial range stage _ ih =>
    have rule := stage.contract size cap range
    exact Samples.restart_nonneg rule.upper
      (add_nonneg stage.fee_nonneg (Reserve.cut_nonnegative rule.rule ih)) t

theorem Process.limit_nonneg (run : Process x Z w F L R M c cost done)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) : 0 ≤ c :=
  ge_of_tendsto (run.tends size cap).1 (Eventually.of_forall (run.cost_nonneg size cap))

end Partial

namespace Hierarchy

variable [Fintype I] {S : State G} {P : Profile G L} {h D : ℕ}

theorem Process.cost_nonneg (run : Process P x h D S c cost done) (t : ℕ) :
    0 ≤ cost t := by
  induction run with
  | finish => exact Nat.cast_nonneg _
  | restart _ _ _ ih => exact add_nonneg (Nat.cast_nonneg _) ih
  | @trial D M q c cost done _ _ pos _ _ _ ih =>
    change 0 ≤ q.retry M (P.allow D) (fun a => cost a t) t
    rw [Draw.retry_eq pos]
    exact Retry.truncate_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ih t

theorem Process.limit_nonneg (run : Process P x h D S c cost done) : 0 ≤ c :=
  ge_of_tendsto run.tends.1 (Eventually.of_forall run.cost_nonneg)

end Hierarchy
end ModularGame
