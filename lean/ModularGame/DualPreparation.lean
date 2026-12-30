import ModularGame.DualReflection
import ModularGame.TradeRetry
import ModularGame.Fourier
import ModularGame.SampleLoss

/-!
# Simultaneous preparation of both vacancy sets

The forecast of every terminal statistic of unused destinations
coincides with the source-hole forecast on the inverse matching.
The two Fourier tail estimates require no independence.
-/
open Finset
noncomputable section
namespace ModularGame.Mixing
open Matching Endpoints Samples

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {M N : Matching I G} {x : I → G} {j B : ℕ} {a : ℝ}

theorem dual_forecast (d : M.Dual N x) (ok : M.Valid x) (f : Finset G → ℝ) (j : ℕ) :
    forecast x (fun P => f (P.vacant x)) j M =
      forecast (-x) (fun P => f P.holes) j N := by
  induction j generalizing M N with
  | zero => rw [forecast,forecast,d.holes]
  | succ j ih =>
    choose pair paired using pairing_exists ok
    obtain ⟨inj,img⟩ := Trade.bijection ok paired
    have eq : events N = (events M).image (Trade.toVacant pair) := by
      rw [events,d.holes,img]
      rfl
    rw [forecast,forecast,eq,card_image_iff.mpr inj,sum_image inj]
    apply congrArg (· / ((events M).card:ℝ))
    apply sum_congr rfl
    rintro ⟨h,s⟩ hs
    have mem : s ∈ M.holes := (mem_product.mp hs).2
    obtain ⟨L,trace⟩ := paired h s mem
    exact ih (d.flip ok (mem_holes.mp mem) trace) (swap_valid ok hs)

def Good (H : Finset G) (B : ℕ) :=
  ∀ χ ≠ 0, ‖Endpoints.spectrum H χ‖^2 ≤ B

def Prepared (M : Matching I G) (x : I → G) (B : ℕ) :=
  Good M.holes B ∧ Good (M.vacant x) B

theorem single_side (ok : M.Valid x) (pos : 0 < M.holes.card)
    (ap : 0 ≤ a) (cap : (2*(bias M.holes.card j+a))^2 ≤ B) :
    forecast x (fun N => flag (¬ Good N.holes B)) j M ≤
      4*(Fintype.card G:ℝ)*Real.exp (-(a^2)/(18*M.holes.card)) := by
  classical
  apply le_trans _ (spectral_tail ok pos j ap)
  apply forecast_mono
  intro N
  by_cases bad : ¬ Good N.holes B
  · have high : ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
        2*(bias M.holes.card j+a) ≤ ‖spectrum N.holes χ‖ := by
      by_contra! h
      exact bad fun χ ne => (pow_le_pow_left₀ (norm_nonneg _) (h χ ne).le 2).trans cap
    rw [flag_of bad,ite_eq_left high]
  rw [flag_not bad]
  split <;> norm_num

theorem both_sides (ok : M.Valid x) (pos : 0 < M.holes.card)
    (ap : 0 ≤ a) (cap : (2*(bias M.holes.card j+a))^2 ≤ B) :
    forecast x (fun N => flag (¬ Prepared N x B)) j M ≤
      8*(Fintype.card G:ℝ)*Real.exp (-(a^2)/(18*M.holes.card)) := by
  let d := dual_inverse M x
  have count : (M.inverse x).holes.card = M.holes.card := by rw [d.holes,ok.card_vacant]
  have first := single_side ok pos ap cap
  have last := single_side (B:=B) (j:=j) (d.valid ok) (by rwa [count]) ap (by rwa [count])
  rw [← dual_forecast d ok (fun H => flag (¬ Good H B)),count] at last
  have sum := add_le_add first last
  rw [← forecast_add] at sum
  apply le_trans _ (sum.trans_eq (by ring))
  apply forecast_mono
  intro N
  unfold Prepared flag
  split_ifs <;> norm_num
  all_goals tauto

end ModularGame.Mixing
