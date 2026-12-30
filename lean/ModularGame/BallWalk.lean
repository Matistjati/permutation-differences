import ModularGame.WalkSetting

/-!
# A sampled walk criterion using only generator masses and a ball

The time parameter w can be increased to cover a spread estimate
with a weak spectral gap. There is no assumption on any Fourier
coefficient in the final statement.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Samples.Scale

variable {n w u H r : ℕ}

theorem gap_choice (wp : 0 < w) (big : n < 2^u) (enough : u ≤ w)
    (duration : r^2*H*u ≤ w) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ 16*(r:ℝ)^2*H*ε ≤ 1 ∧ (n:ℝ) ≤ Real.exp (time w*ε) := by
  let ε := (u:ℝ)/time w
  have pos : 0 < (time w:ℝ) := by unfold time; positivity
  refine ⟨ε,div_nonneg (Nat.cast_nonneg _) pos.le,?_,?_,?_⟩
  · rw [show ε = _ from rfl,div_le_one pos]
    exact_mod_cast (show u ≤ time w by unfold time; omega)
  · unfold ε
    rw [← mul_div_assoc,div_le_one pos]
    exact_mod_cast (show 16*r^2*H*u ≤ time w by
      unfold time; linarith only [duration])
  unfold ε
  rw [mul_div_cancel₀ _ pos.ne']
  exact Few.log_envelope big

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {x : I → G} {X : Finset I} {M : Matching I G}
  {S : Finset G} {m A K Q L : ℕ}

theorem Range.ball_conditions (c : Range (Fintype.card G) m X.card w A Q)
    (big : Fintype.card G < 2^u) (enough : u ≤ w) (duration : r^2*H*u ≤ w)
    (mass : ∀ a ∈ S, 1 ≤ H*law (values x X) a)
    (wide : Q ≤ K*(Flow.ball S r).card) :
    Conditions x X m w Q (time w) (moment (4*K) w) (load A w Q) (ratio A w) := by
  have : Nonempty ↥X := by simpa [nonempty_coe_sort,Finset.Nonempty] using card_pos.mp c.nonempty
  obtain ⟨ε,ep,es,size,mix⟩ := gap_choice c.wp big enough duration
  obtain ⟨D,spread,le⟩ := Smooth.ball_spread (law_kernel (values x X))
    (Nat.cast_nonneg H) ep es mass size mix
  apply c.spread_conditions spread
  linarith only [Nat.mul_le_mul_right D.card wide,Nat.mul_le_mul_left K le]

variable [DecidableEq I] [Fintype I] [Nonempty ↥X]

theorem ball_walk (ok : M.Valid x) (dis : Disjoint M.used X)
    (s : Setting (Fintype.card G) M.holes.card X.card w A L)
    (big : Fintype.card G < 2^u) (enough : u ≤ w) (duration : r^2*H*u ≤ w)
    (mass : ∀ a ∈ S, 1 ≤ H*law (values x X) a)
    (wide : quota (Fintype.card G) M.holes.card L ≤ K*(Flow.ball S r).card)
    (policy : Policy x X (quota (Fintype.card G) M.holes.card L) (time w)) :
    let Q := quota (Fintype.card G) M.holes.card L
    let p := Mixing.forecast x (policy.rate (moment (4*K) w) (load A w Q) (ratio A w))
      (Few.steps M.holes.card w) M
    let b := charge x M Q (time w) w
    105/512 ≤ p ∧ p ≤ 1 ∧ Tendsto (restart p p) atTop (nhds 1) ∧
      Tendsto (restart p b) atTop (nhds (b/p)) ∧ b/p ≤ 180*(Fintype.card G:ℝ)*w :=
  policy.retry ok dis (s.range.ball_conditions big enough duration mass wide) s.range.samples

end ModularGame.Samples.Scale
