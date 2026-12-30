import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform repeat-until-accepted sampling

Each draw incurs a fixed fee. The continuation payoff may depend on
the accepted draw. Truncating at t draws and taking the limit proves
the exact mean, including the cost of rejected draws.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Retry

variable {α : Type*} [DecidableEq α] {Ω E : Finset α}

def truncate (Ω E : Finset α) (fee : ℝ) (pay : α → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => (∑ p ∈ Ω, (fee + if p ∈ E then pay p else truncate Ω E fee pay t)) / Ω.card

omit [DecidableEq α] in
def mean (Ω E : Finset α) (fee : ℝ) (pay : α → ℝ) :=
  (Ω.card * fee + ∑ p ∈ E, pay p) / E.card

theorem advance (sub : E ⊆ Ω) (fee : ℝ) (pay : α → ℝ) (t : ℕ) :
    truncate Ω E fee pay (t+1) =
      (Ω.card * fee + (∑ p ∈ E, pay p) +
        ((Ω.card : ℝ) - E.card) * truncate Ω E fee pay t) / Ω.card := by
  rw [truncate,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_sdiff sub]
  have yes (p : α) (hp : p ∈ E) :
      (if p ∈ E then pay p else truncate Ω E fee pay t) = pay p := ite_eq_left hp
  have no (p : α) (hp : p ∈ Ω \ E) :
      (if p ∈ E then pay p else truncate Ω E fee pay t) = truncate Ω E fee pay t :=
    ite_eq_right (mem_sdiff.mp hp).2
  rw [sum_congr rfl yes,sum_congr rfl no,sum_const,nsmul_eq_mul,
    card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),add_comm _ (∑ p ∈ E, pay p),
    add_assoc]

theorem formula (sub : E ⊆ Ω) (pos : 0 < E.card) (fee : ℝ) (pay : α → ℝ) (t : ℕ) :
    truncate Ω E fee pay t =
      (1-(((Ω.card:ℝ)-E.card) / Ω.card)^t)*mean Ω E fee pay := by
  induction t with
  | zero => simp [truncate]
  | succ t ih =>
    have ep : (0:ℝ) < E.card := by positivity
    have op : (0:ℝ) < Ω.card := Nat.cast_pos.mpr (pos.trans_le (card_le_card sub))
    rw [advance sub,ih,pow_succ,mean]
    generalize (((Ω.card:ℝ)-E.card) / Ω.card)^t = a
    field_simp
    ring

theorem limit (sub : E ⊆ Ω) (pos : 0 < E.card) (fee : ℝ) (pay : α → ℝ) :
    Tendsto (truncate Ω E fee pay) atTop (nhds (mean Ω E fee pay)) := by
  have ep : (0:ℝ) < E.card := by positivity
  have op : (0:ℝ) < Ω.card := Nat.cast_pos.mpr (pos.trans_le (card_le_card sub))
  have small : ((Ω.card:ℝ)-E.card) / Ω.card < 1 := (div_lt_one op).mpr (by linarith)
  have nonneg : 0 ≤ ((Ω.card:ℝ)-E.card) / Ω.card :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card sub))) op.le
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one nonneg small
  have r := ((tendsto_const_nhds (x:=(1:ℝ))).sub h).mul
    (tendsto_const_nhds (x:=mean Ω E fee pay))
  simpa only [sub_zero,one_mul,funext (formula sub pos fee pay)] using r

theorem event (sub : E ⊆ Ω) (pos : 0 < E.card) (P : α → Prop) [DecidablePred P] :
    Tendsto (truncate Ω E 0 (fun p => if P p then 1 else 0)) atTop
      (nhds (((E.filter P).card:ℝ) / E.card)) := by
  simpa only [mean,mul_zero,zero_add,sum_boole] using
    limit sub pos 0 (fun p => if P p then 1 else 0)

theorem succeeds (sub : E ⊆ Ω) (pos : 0 < E.card) :
    Tendsto (truncate Ω E 0 (fun _ => 1)) atTop (nhds 1) := by
  simpa [mean,show (E.card:ℝ) ≠ 0 by positivity] using limit sub pos 0 (fun _ => 1)

omit [DecidableEq α] in
theorem scaled (pos : 0 < E.card) (Ω : Finset α) (fee : ℝ) (pay : α → ℝ)
    {c : α → ℝ} {a B : ℝ} (le : ∀ p ∈ E, c p * a ≤ B) :
    mean Ω E fee (fun p => pay p + c p) * a ≤ mean Ω E fee pay * a + B := by
  have ep : (0:ℝ) < E.card := by positivity
  have h := sum_le_sum le
  rw [← sum_mul,sum_const,nsmul_eq_mul] at h
  rw [mean,mean,sum_add_distrib,← add_assoc,add_div,add_mul]
  exact add_le_add le_rfl (by rw [div_mul_eq_mul_div,div_le_iff₀ ep,mul_comm B]; exact h)

theorem reindex {β : Type*} [DecidableEq β] {π : α → β} {Ω' E' : Finset β}
    (inj : Set.InjOn π ↑Ω) (onto : Ω.image π = Ω') (mem : ∀ p ∈ Ω, π p ∈ E' ↔ p ∈ E)
    (fee : ℝ) (pay : β → ℝ) (t : ℕ) :
    truncate Ω' E' fee pay t = truncate Ω E fee (pay ∘ π) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [truncate,truncate,ih,← onto,card_image_iff.mpr inj,sum_image inj]
    apply congrArg (· / (Ω.card:ℝ))
    apply sum_congr rfl
    intro p hp
    simp only [mem p hp,Function.comp_apply]

end ModularGame.Retry
