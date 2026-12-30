import ModularGame.Retry

/-!
# Limits for repeated sampling with changing continuation payoffs

One truncation level applies simultaneously at all nodes of a finite
tree. This avoids any interchange of iterated limits.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Retry

variable {α : Type*} [DecidableEq α] {Ω E : Finset α}

theorem iterated_limit (sub : E ⊆ Ω) (pos : 0 < E.card) (fee : ℝ)
    {c : α → ℕ → ℝ} {pay : α → ℝ}
    (h : ∀ p ∈ E, Tendsto (c p) atTop (nhds (pay p))) :
    Tendsto (fun t => truncate Ω E fee (fun p => c p t) t) atTop
      (nhds (mean Ω E fee pay)) := by
  have ep : (0:ℝ) < E.card := by positivity
  have op : (0:ℝ) < Ω.card := Nat.cast_pos.mpr (pos.trans_le (card_le_card sub))
  have small : ((Ω.card:ℝ)-E.card) / Ω.card < 1 := (div_lt_one op).mpr (by linarith)
  have nonneg : 0 ≤ ((Ω.card:ℝ)-E.card) / Ω.card :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card sub))) op.le
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one nonneg small
  have val := ((tendsto_finsetSum E h).const_add (Ω.card*fee)).div_const (E.card:ℝ)
  have r := ((tendsto_const_nhds (x:=(1:ℝ))).sub decay).mul val
  rw [tendsto_congr (fun t => formula sub pos fee (fun p => c p t) t)]
  simpa only [sub_zero,one_mul,mean] using r

theorem iterated_success (sub : E ⊆ Ω) (pos : 0 < E.card)
    {c : α → ℕ → ℝ} (h : ∀ p ∈ E, Tendsto (c p) atTop (nhds 1)) :
    Tendsto (fun t => truncate Ω E 0 (fun p => c p t) t) atTop (nhds 1) := by
  simpa [mean,show (E.card:ℝ) ≠ 0 by positivity] using
    iterated_limit sub pos 0 (pay:=fun _ => 1) h

end ModularGame.Retry
