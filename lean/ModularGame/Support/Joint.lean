import ModularGame.Support.Acquire

/-!
# A joint trial including acquisition and the walk

The event that a pool works for every large unused subpool does
not need to be tested. The success probability lower bound here
averages over the exchanges as well as over all walk stages.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support
open Samples Scale

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m d n w A Q K F : ℕ} {eval : Law I G} {c : ℝ}

def result (x : I → G) (w A Q K : ℕ) (policy : ∀ T, Policy x T Q (time w)) : Test I G :=
  fun N T => Mixing.forecast x ((policy T).rate (moment (256*K) w) (load A w Q) (ratio A w))
    (Few.steps N.holes.card w) N

def work (x : I → G) (w Q : ℕ) : Test I G :=
  fun N _ => charge x N Q (time w) w

theorem Acquisition.success (a : Acquisition x Z m M d eval c)
    (range : Range (Fintype.card G) m d w A Q)
    (cap : ∀ v, freq Z x v ≤ F) (many : Q*F ≤ K*Z.card) (pop : 0 < Z.card)
    (policy : ∀ T, Policy x T Q (time w)) :
    1/8 ≤ eval (result x w A Q K policy) ∧ eval (result x w A Q K policy) ≤ 1 := by
  let score := result x w A Q K policy
  have line (N : Matching I G) (T : Finset I) (held : Held x Z m N T) (sz : T.card = (∅ : Finset I).card+d) :
      105/512 ≤ score N T + failure x Z N T ∧ score N T ≤ 1 := by
    have counts : T.card = d := by simpa using sz
    have pos : 0 < N.holes.card := by rw [held.holes]; exact range.mp
    have : Nonempty ↥T := by
      simpa [nonempty_coe_sort,Finset.Nonempty] using card_pos.mp
        (by rw [counts]; exact range.nonempty : 0 < T.card)
    refine ⟨?_,(policy T).probability held.ok pos _ _ _ _⟩
    unfold failure
    split
    next good =>
      have phase : Range (Fintype.card G) N.holes.card T.card w A Q := by
        rwa [held.holes,counts]
      rw [add_zero]
      exact (policy T).success held.ok held.apart
        (good.conditions (Subset.refl _) (by omega) cap many pop phase)
    have nn : 0 ≤ score N T := by
      have low := Mixing.forecast_mono x ((policy T).rate_nn (moment (256*K) w)
        (load A w Q) (ratio A w)) N (Few.steps N.holes.card w)
      rwa [Append.forecast_const held.ok pos] at low
    linarith
  have low := a.tree.mono (fun N T held sz => (line N T held sz).1)
  have high := a.tree.mono (fun N T held sz => (line N T held sz).2)
  rw [a.tree.const,a.tree.add] at low
  rw [a.tree.const] at high
  exact ⟨by change 1/8 ≤ eval score; linarith only [low,a.error],high⟩

theorem Acquisition.cost (a : Acquisition x Z m M d eval c)
    (size : Fintype.card I = Fintype.card G)
    (range : Range (Fintype.card G) m d w A Q) :
    (c + eval (work x w Q))*Z.card ≤ 38*(Fintype.card G:ℝ)^2*w := by
  have line (N : Matching I G) (T : Finset I) (held : Held x Z m N T) (_ : T.card = (∅ : Finset I).card+d) :
      work x w Q N T ≤ 36*(Fintype.card G:ℝ)*w := by
    exact charge_bound held.ok (by rw [held.holes]; exact range.mp) range.wp
      (by rw [held.holes]; exact range.samples)
  have high := a.tree.mono line
  rw [a.tree.const] at high
  have small : (Z.card:ℝ) ≤ Fintype.card G := by exact_mod_cast (card_le_univ Z).trans size.le
  have wp : 1 ≤ (w:ℝ) := by exact_mod_cast range.wp
  have le := mul_le_mul high small (Nat.cast_nonneg _) (by positivity)
  linarith only [a.price,le,mul_le_mul_of_nonneg_left wp (sq_nonneg (Fintype.card G:ℝ))]

theorem Acquisition.retry (a : Acquisition x Z m M d eval c)
    (size : Fintype.card I = Fintype.card G)
    (range : Range (Fintype.card G) m d w A Q)
    (cap : ∀ v, freq Z x v ≤ F) (many : Q*F ≤ K*Z.card) (pop : 0 < Z.card)
    (policy : ∀ T, Policy x T Q (time w)) :
    let p := eval (result x w A Q K policy)
    let b := c + eval (work x w Q)
    1/8 ≤ p ∧ p ≤ 1 ∧ Tendsto (restart p p) atTop (nhds 1) ∧
      Tendsto (restart p b) atTop (nhds (b/p)) ∧ b/p * Z.card ≤ 304*(Fintype.card G:ℝ)^2*w := by
  intro p b
  obtain ⟨low,high⟩ := a.success range cap many pop policy
  change 1/8 ≤ p at low
  have pos : 0 < p := by linarith
  refine ⟨low,high,restart_success pos high,restart_limit pos high b,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  have pay : b*Z.card ≤ 38*(Fintype.card G:ℝ)^2*w := a.cost size range
  linarith only [pay,mul_le_mul_of_nonneg_left low
    (show 0 ≤ (Fintype.card G:ℝ)^2*w by positivity)]

end ModularGame.Support
