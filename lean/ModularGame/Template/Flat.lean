import ModularGame.Template.Coins
import ModularGame.Template.Randomize
import ModularGame.Errors

/-!
# Simultaneous spectral and overlap estimates on unused destinations
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Mixing Endpoints

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {X R : Finset G} {Q : Matching G G} {x : G → G}

def failure (P : Problem G) (X : Finset G) (m : ℕ) (Q : Matching G G) : ℝ :=
  if Append.limit Q.holes X P.W ∧
      ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum Q.holes χ‖^2 ≤ (↑(P.W*m:ℕ):ℝ)
  then 0 else 1

omit [DecidableEq G] in
theorem mix_shape {m : ℕ} (size : X.card = P.p) (pos : 0 < m) (high : m ≤ P.maxHoles) :
    m*X.card ≤ Fintype.card G ∧ Few.overlap (Fintype.card G) m X.card P.w ≤ P.W ∧
    Few.spectral m P.w ≤ P.W*m := by
  have tight : X.card*m^2 ≤ Fintype.card G := by
    rw [size]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)).trans P.mixRoom
  have low : (X.card*m^2) ⌈/⌉ Fintype.card G ≤ 1 := by
    rw [ceilDiv_le_iff_le_mul Fintype.card_pos]
    simpa using tight
  have work : 4096*P.w ≤ P.W := by
    unfold Scales.W
    have := P.wp
    nlinarith
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show m ≤ m^2 by
      rw [sq]; exact Nat.le_mul_of_pos_left _ pos)).trans tight
  · unfold Few.overlap
    apply (Nat.mul_le_mul_left (4096*P.w^2) (by omega :
      1 + (X.card*m^2) ⌈/⌉ Fintype.card G ≤ 2)).trans
    unfold Scales.W
    omega
  unfold Few.spectral
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ work

theorem tails (ok : Q.Valid x) (pos : 0 < Q.holes.card)
    (size : X.card = P.p) (high : Q.holes.card ≤ P.maxHoles) :
    (randomize x (Few.steps Q.holes.card P.w) Q).mean (failure P X Q.holes.card) ≤ 1/2 := by
  let m := Q.holes.card
  let w := P.w
  let j := Few.steps m w
  let a := Few.margin m w
  let K := Few.overlap (Fintype.card G) m X.card w
  let highChar (T : Matching G G) : ℝ :=
    if ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ 2*(bias m j+a) ≤ ‖spectrum T.holes χ‖ then 1 else 0
  let off (T : Matching G G) := Append.noLimit T.holes X K
  obtain ⟨room,lim,cap⟩ := mix_shape size pos high
  have chars := Few.spectral_cap pos P.logPos ((card_le_univ Q.holes).trans_lt P.big)
  have both (T : Matching G G) : failure P X m T ≤ off T + highChar T := by
    have nn : 0 ≤ off T := by unfold off Append.noLimit; split <;> norm_num
    have np : 0 ≤ highChar T := by unfold highChar; split <;> norm_num
    unfold failure
    split
    · exact add_nonneg nn np
    next bad =>
      by_cases good : Append.limit T.holes X K
      · have hit : ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ 2*(bias m j+a) ≤ ‖spectrum T.holes χ‖ := by
          by_contra! h
          apply bad
          refine ⟨fun v => (good v).trans lim,fun χ ne => ?_⟩
          exact (pow_le_pow_left₀ (norm_nonneg _) (h χ ne).le 2).trans
            (chars.trans (Nat.cast_le.mpr cap))
        unfold highChar
        rw [ite_eq_left hit]
        exact le_add_of_nonneg_left nn
      unfold off Append.noLimit
      rw [ite_eq_right good]
      exact le_add_of_nonneg_right np
  have tp : 0 < (Few.terminal w:ℝ) := by
    have := P.logPos
    unfold Few.terminal w
    positivity
  have event := add_le_add (Append.limit_tail ok pos X j K tp)
    (spectral_tail ok pos j (Few.margin_nn m w))
  rw [steps_mean ok pos]
  apply (forecast_mono x both Q j).trans
  rw [forecast_add]
  apply event.trans
  apply le_trans _ (Few.total_error Fintype.card_pos pos P.wp room
    (by rw [size]; exact P.poolPos : 0 < X.card) le_rfl P.big)
  unfold Append.totalError
  rw [add_assoc]
  exact le_add_of_nonneg_left (by unfold Flow.errorRate bias; positivity)

end ModularGame.Template
