import ModularGame.MixingJoint.Law

/-!
# Simultaneous tail bounds for a single mixing experiment

The estimates below hold for every positive integer w with n < 2^w.
They apply the character and directed difference bounds to the matching
marginal, while the coupon bound applies to the joint draw.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.MixingJoint
open Mixing Endpoints
open Few (steps decay envelope)

variable {n m w : ℕ}

theorem difference_decay (np : 0 < n) (wp : 0 < w)
    (small : (m:ℝ) ≤ 2 * Real.sqrt n) :
    Real.exp (-(8192 * (w:ℝ)^2)/2 + 2 * (steps m w:ℝ)^2/n) ≤ decay w := by
  have pos : (0:ℝ) < n := by exact_mod_cast np
  have one : (1:ℝ) ≤ w := by exact_mod_cast wp
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) small 2
  rw [mul_pow,Real.sq_sqrt pos.le] at sq
  have upper : 2 * (steps m w:ℝ)^2/n ≤ 2048 * (w:ℝ)^2 := by
    rw [div_le_iff₀ pos,steps]
    push_cast
    linarith [mul_le_mul_of_nonneg_right sq (sq_nonneg (w:ℝ))]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem error_bound (np : 0 < n) (size : m ≤ n) (wp : 0 < w) (big : n < 2^w) :
    decay w * m + 4 * (n:ℝ) * decay w + n * (decay w * m + decay w) ≤
      1 / (n:ℝ)^6 := by
  have en := Few.log_envelope big
  have em : (m:ℝ) ≤ envelope w := le_trans (by exact_mod_cast size) en
  have ep : 0 ≤ envelope w := le_trans zero_le_one (Few.one_envelope w)
  have dp : 0 ≤ decay w := (Real.exp_pos _).le
  have eq : envelope w ^ 8 * decay w = Real.exp (-(8*(w:ℝ))) := by
    unfold envelope decay
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring_nf
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (decay w * envelope w + 4 * envelope w * decay w +
        envelope w * (decay w * envelope w + decay w)) * envelope w ^ 6 := by gcongr
    _ ≤ 7 * (envelope w ^ 8 * decay w) := by
      have prod := mul_le_mul_of_nonneg_right (Few.one_envelope w)
        (show 0 ≤ envelope w ^ 7 * decay w by positivity)
      linarith
    _ ≤ 1 := by
      rw [eq,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      have one : (1:ℝ) ≤ w := by exact_mod_cast wp
      linarith [Real.add_one_le_exp (8*(w:ℝ))]

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G}

def Flat (S : Finset G) (m w : ℕ) :=
  ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum S χ‖ ≤ 50 * Real.sqrt ((m:ℝ)*w)

def Spread (S : Finset G) (m w : ℕ) :=
  (m:ℝ) ≤ 2 * Real.sqrt (Fintype.card G) →
    ∀ z : G, z ≠ 0 → (overlap S z:ℝ) ≤ 8192 * (w:ℝ)^2

theorem flat_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (wp : 0 < w) (big : Fintype.card G < 2^w) :
    forecast x (fun N => if Flat N.holes M.holes.card w then 0 else 1)
      (steps M.holes.card w) M ≤ 4 * (Fintype.card G:ℝ) * decay w := by
  let m := M.holes.card
  have one : 1 ≤ (m:ℝ)*w := by exact_mod_cast Nat.mul_pos pos wp
  have small : m < 2^w := lt_of_le_of_lt (card_le_univ _) big
  have hi : 2 * (bias m (steps m w) + Few.margin m w) ≤ 50 * Real.sqrt ((m:ℝ)*w) := by
    unfold Few.margin
    linarith [Few.bias_one pos small,Real.one_le_sqrt.mpr one]
  have estimate := (spectral_tail ok pos (steps m w) (Few.margin_nn m w)).trans
    (mul_le_mul_of_nonneg_left (Few.spectral_decay pos w) (by positivity))
  apply le_trans _ estimate
  apply forecast_mono
  intro N
  split
  · split <;> norm_num
  next bad =>
    unfold Flat at bad
    push Not at bad
    obtain ⟨χ,nz,large⟩ := bad
    exact le_of_eq (ite_eq_left (show ∃ φ : AddChar G ℂ, φ ≠ 0 ∧
      2 * (bias m (steps m w) + Few.margin m w) ≤ ‖spectrum N.holes φ‖ from
        ⟨χ,nz,hi.trans large.le⟩)).symm

theorem spread_tail (ok : M.Valid x) (pos : 0 < M.holes.card) (wp : 0 < w) :
    forecast x (fun N => if Spread N.holes M.holes.card w then 0 else 1)
      (steps M.holes.card w) M ≤
        (Fintype.card G:ℝ) * (decay w * M.holes.card + decay w) := by
  let m := M.holes.card
  let j := steps m w
  have dp : 0 ≤ decay w := (Real.exp_pos _).le
  by_cases small : (M.holes.card:ℝ) ≤ 2 * Real.sqrt (Fintype.card G)
  · let U : Finset G := univ.erase 0
    let bad (z : G) (N : Matching I G) : ℝ :=
      if 8192 * (w:ℝ)^2 ≤ (overlap N.holes z:ℝ) then 1 else 0
    have line (z : G) (hz : z ∈ U) :
        forecast x (bad z) j M ≤ decay w * m + decay w := by
      apply (difference ok pos (mem_erase.mp hz).1 (8192 * (w:ℝ)^2) j).trans
      rw [show j = steps M.holes.card w by rfl,Few.bias_decay pos]
      exact add_le_add le_rfl (difference_decay Fintype.card_pos wp small)
    have estimate := sum_le_card_nsmul _ _ _ line
    rw [nsmul_eq_mul,← forecast_sum] at estimate
    apply le_trans _ (estimate.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_univ U) (by positivity)))
    apply forecast_mono
    intro N
    have nn (z : G) (_ : z ∈ U) : 0 ≤ bad z N := by unfold bad; split <;> norm_num
    split
    · exact sum_nonneg nn
    next fail =>
      have badAt : ¬ ∀ z : G, z ≠ 0 → (overlap N.holes z:ℝ) ≤ 8192 * (w:ℝ)^2 :=
        fun h => fail (fun _ => h)
      push Not at badAt
      obtain ⟨z,nz,large⟩ := badAt
      have hz : z ∈ U := mem_erase.mpr ⟨nz,mem_univ _⟩
      exact le_trans (by simp [bad,large.le] : 1 ≤ bad z N) (single_le_sum nn hz)
  · simp only [Spread,small,false_implies,ite_true]
    rw [← matching,(law ok pos _).constant,mul_zero]
    positivity

end ModularGame.MixingJoint
