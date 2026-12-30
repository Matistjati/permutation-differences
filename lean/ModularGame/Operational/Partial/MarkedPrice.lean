import ModularGame.Operational.Partial.Synchronized
import ModularGame.Outputs.EarlyPrice

/-!
# Nonnegative charges in the synchronized processes

Even an interrupted acquisition pays only nonnegative exchange costs.
The continuation is evaluated on actual legal successors, which is
enough to transfer the bound through each finite retry.
-/
open Finset
noncomputable section
namespace ModularGame

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d w Q R : ℕ} {c : ℝ} {cost done : ℕ → ℝ}

namespace Support

theorem Truncated.price {a : Law I G} {sample : Tests I G}
    (run : Truncated x Z m M X d a c sample cost) (t : ℕ) : 0 ≤ cost t := by
  induction run with
  | done => exact le_rfl
  | next _ _ _ _ ih =>
    exact Retry.truncate_nonneg zero_le_one
      (fun p hp => add_nonneg (Nat.cast_nonneg _) (ih p hp)) t

end Support

namespace Operational.Early
open Support

variable {p b : ℝ} {K : (Matching I G → ℝ) → ℝ} {U : Response I G}

theorem Actual.price (record : Actual x Z M w Q R p b K U) (t : ℕ) :
    0 ≤ U.fee t := by
  obtain ⟨a,c,policy,sample,fee,_,tr,rfl,rfl,rfl,rfl⟩ := record
  exact add_nonneg (tr.price t) (Reserve.cut_nonnegative (tr.law t).1
    (u:=fun z => work x w Q z.1 z.2) (fun _ _ => Samples.charge_nonneg _ _ _ _ _))

omit [DecidableEq G] [Fintype G] [AddCommGroup G] [DecidableEq I] in
theorem Sound.price {P : Matching I G → Prop} (h : Sound P p b K U)
    {child : Matching I G → ℕ → ℝ} (t : ℕ) (fee : 0 ≤ U.fee t)
    (ih : ∀ N, P N → 0 ≤ child N t) : 0 ≤ U.pay child t :=
  Samples.restart_nonneg (h.cap t)
    (add_nonneg fee (Reserve.cut_nonnegative (h.law t) (u:=fun N => child N t)
      (fun N hn => ih N hn.1))) t

variable [Fintype I]

theorem CappedDelivery.price {F L : ℕ} {eval : (Matching I G → ℝ) → ℝ}
    {cut : (Matching I G → ℝ) → ℕ → ℝ}
    (run : CappedDelivery x Z w F L R M c cost done eval cut)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) (t : ℕ) :
    0 ≤ cost t := by
  induction run with
  | finish => exact le_rfl
  | first _ _ _ _ _ ih =>
    exact div_nonneg (sum_nonneg fun j hj => add_nonneg (Nat.cast_nonneg _) (ih j hj))
      (Nat.cast_nonneg _)
  | trial range _ record _ ih =>
    exact (partial_sound record range size cap).price t (record.price t) ih

theorem Paired.price {E F : TestsOf I G} {paid ready : ℕ → ℝ}
    (run : Paired x w M c cost done E paid ready F)
    (size : Fintype.card I = Fintype.card G) (t : ℕ) : 0 ≤ paid t := by
  induction run with
  | finish => exact Nat.cast_nonneg _
  | first _ _ _ _ ih =>
    exact div_nonneg (sum_nonneg fun j hj => add_nonneg (Nat.cast_nonneg _) (ih j hj))
      (Nat.cast_nonneg _)
  | trial range _ eq inj record _ ih =>
    exact (dense_sound record eq inj range size).price t (record.price t) ih

end Operational.Early
end ModularGame
