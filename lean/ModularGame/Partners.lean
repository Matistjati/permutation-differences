import ModularGame.ManyScale
import ModularGame.Flips

/-!
# Mixing for protected partners

From any valid starting matching, randomize all holes first. The
nontrivial character sums then meet the packing threshold with
probability at least one half. There is such a trace using at most
64 n w successful predecessor lookups.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching Mixing Endpoints

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {w m : ℕ}

open scoped Classical in
def failed (m w : ℕ) (N : Matching I G) : ℝ :=
  if Prune.Flat N.holes (Few.spectral m w) then 0 else 1

open scoped Classical in
theorem flat_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) :
    forecast x (failed M.holes.card w) (Few.steps M.holes.card w) M ≤ 1/2 := by
  let m := M.holes.card
  let a := Few.margin m w
  let j := Few.steps m w
  let high (N : Matching I G) : ℝ := if ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
        2 * (bias m j + a) ≤ ‖spectrum N.holes χ‖ then 1 else 0
  have cap := Few.spectral_cap pos (by omega : 0 < w) ((card_le_univ M.holes).trans_lt big)
  have dom (N : Matching I G) : failed m w N ≤ high N := by
    unfold failed high
    split
    next => split <;> norm_num
    next bad =>
      have hit : ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ 2*(bias m j+a) ≤ ‖spectrum N.holes χ‖ := by
        by_contra! h
        apply bad
        intro χ ne
        exact (pow_le_pow_left₀ (norm_nonneg _) (h χ ne).le 2).trans cap
      rw [ite_eq_left hit]
  have estimate := (forecast_mono x dom M j).trans (spectral_tail ok pos j (Few.margin_nn m w))
  apply estimate.trans
  apply le_trans _ (Few.direct_error Fintype.card_pos pos wl
    (by rw [mul_one]; exact card_le_univ M.holes) (by decide : 0 < 1) big)
  unfold Direct.totalError
  exact le_add_of_nonneg_left (by unfold Flow.errorRate bias; positivity)

theorem flatten (ok : M.Valid x) (pos : 0 < M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) :
    ∃ (N : Matching I G) (z : ℕ), Few.Flips x M (Few.steps M.holes.card w) N z ∧
      Prune.Flat N.holes (Few.spectral M.holes.card w) ∧ z ≤ 64*Fintype.card G*w := by
  by_contra! h
  have wp : 0 < w := by omega
  let C : ℝ := 64*Fintype.card G*w
  have cp : 0 < C := by unfold C; positivity
  have dom (N : Matching I G) (z : ℕ) (run : Few.Flips x M (Few.steps M.holes.card w) N z) :
      C ≤ z + C * failed M.holes.card w N := by
    unfold failed
    split
    next good =>
      rw [mul_zero,add_zero]
      unfold C
      exact_mod_cast (h N z run good).le
    next => rw [mul_one]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have a := Few.average ok pos _ C C dom
  have b := mul_le_mul_of_nonneg_left (flat_tail ok pos big wl) cp.le
  unfold C at a b cp
  linarith only [a,b,cp,Few.flip_work ok pos w]

end ModularGame.Many
