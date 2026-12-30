import ModularGame.Outputs.Partial
import ModularGame.Retry

/-!
# Output laws for repeated trials

The same rejection loop acts on the probability of finishing and on
every test of the returned value. At a cutoff, the continuation used
after acceptance may itself depend on that cutoff.
-/
open Finset
noncomputable section
namespace ModularGame.Outputs
open Support

variable {A J : Type*} {P : A → Prop}

theorem averaged {S : Finset J} (pos : 0 < (S.card:ℝ))
    {d : J → ℝ} {E : J → (A → ℝ) → ℝ}
    (laws : ∀ j ∈ S, Moment P (d j) (E j) ∧ d j ≤ 1) :
    Moment P ((∑ j ∈ S, d j) / S.card) (fun f => (∑ j ∈ S, E j f) / S.card) ∧
      (∑ j ∈ S, d j) / (S.card:ℝ) ≤ 1 := by
  refine ⟨(Moment.sum S (fun j hj => (laws j hj).1)).div pos.le,(div_le_one pos).mpr ?_⟩
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (fun j hj => (laws j hj).2)

variable {Ω S : Finset J} [DecidableEq J]

/-- At each step a uniform attempt contributes its sum over the successful
atoms divided by the size of the original sample space. -/
theorem retry_restart (sub : S ⊆ Ω) (op : 0 < (Ω.card:ℝ)) (z : J → ℝ) (t : ℕ) :
    Retry.truncate Ω S 0 z t =
      Samples.restart (S.card/Ω.card) ((∑ j ∈ S, z j) / Ω.card) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Retry.advance sub,ih,Samples.restart]
    field_simp
    ring

theorem truncated (sub : S ⊆ Ω) (pos : 0 < S.card)
    {d : J → ℝ} {E : J → (A → ℝ) → ℝ}
    (laws : ∀ j ∈ S, Moment P (d j) (E j) ∧ d j ≤ 1) (t : ℕ) :
    Moment P (Retry.truncate Ω S 0 d t)
      (fun f => Retry.truncate Ω S 0 (fun j => E j f) t) ∧
      Retry.truncate Ω S 0 d t ≤ 1 := by
  have sp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr pos
  have b : (S.card:ℝ) ≤ Ω.card := Nat.cast_le.mpr (card_le_card sub)
  have op := sp.trans_le b
  simp only [retry_restart sub op]
  have num : (∑ j ∈ S, d j) ≤ (S.card:ℝ) :=
    (sum_le_sum (fun j hj => (laws j hj).2)).trans_eq (by simp)
  exact Reserve.cut_restart ((div_le_one op).mpr b)
    ((Moment.sum S (fun j hj => (laws j hj).1)).div op.le)
    (div_le_div_of_nonneg_right num op.le) t

theorem truncated_mono (sub : S ⊆ Ω) (pos : 0 < S.card) (z : J → ℕ → ℝ)
    (low : ∀ j ∈ S, ∀ t, 0 ≤ z j t) (inc : ∀ j ∈ S, Monotone (z j)) :
    Monotone (fun t => Retry.truncate Ω S 0 (fun j => z j t) t) := by
  have sp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr pos
  have b : (S.card:ℝ) ≤ Ω.card := Nat.cast_le.mpr (card_le_card sub)
  have op := sp.trans_le b
  simp only [retry_restart sub op]
  apply Reserve.cut_restart_mono ((div_le_one op).mpr b)
    (u:=fun t => (∑ j ∈ S, z j t) / Ω.card)
  · exact fun t => div_nonneg (sum_nonneg (fun j hj => low j hj t)) op.le
  exact fun _ _ tu => div_le_div_of_nonneg_right
    (sum_le_sum (fun j hj => inc j hj tu)) op.le

end ModularGame.Outputs
