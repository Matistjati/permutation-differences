import ModularGame.Long.Window
import ModularGame.Long.Preparation

/-!
# Simultaneous preparation for a long batch

The extra overlap tests are fixed by the last-label pool before
randomizing the source holes.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Mixing

theorem pairSmall {n m z w : ℕ} (np : 0 < n) (mp : 0 < m)
    (lo : 16 ≤ w) (big : n < 2^w) (hm : m < 2^w) (prod : m*z ≤ n) :
    n*Append.errorRate n m z (Few.steps m w) (Few.overlap n m z w) (Few.terminal w) ≤ 1/8 := by
  have p := Few.pair_error np mp (by omega : 0 < w) prod big hm
  have low : 2 ≤ Few.envelope w := by
    have le : (16:ℝ) ≤ w := by exact_mod_cast lo
    exact (by linarith : (2:ℝ) ≤ w+1).trans (Real.add_one_le_exp _)
  have nn : 0 ≤ Few.decay w := (Real.exp_pos _).le
  have en : 0 ≤ Few.envelope w := by linarith
  apply (mul_le_mul (Few.log_envelope big) p (by unfold Append.errorRate bias; positivity) en).trans
  linarith only [Few.tail_product lo,
    mul_le_mul_of_nonneg_right low (show 0 ≤ Few.envelope w ^ 2 * Few.decay w by positivity),
    show 0 ≤ Few.envelope w ^ 2 * Few.decay w by positivity]

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {Z : Finset G} {w : ℕ}

def Flat (x : I → G) (m w : ℕ) (Z : Finset G) (N : Matching I G) :=
  Prepared N x (Few.spectral m w) ∧
  Append.limit N.holes Z (Few.overlap (Fintype.card G) m Z.card w)

theorem flat_tail (ok : M.Valid x) (mp : 0 < M.holes.card)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) (prod : M.holes.card*Z.card ≤ Fintype.card G) :
    forecast x (fun N => flag (¬ Flat x M.holes.card w Z N))
      (Few.steps M.holes.card w) M ≤ 1/4 := by
  classical
  let K := Few.overlap (Fintype.card G) M.holes.card Z.card w
  have first := preparation ok mp big lo
  have wp : 0 < w := by omega
  have second := (Append.limit_tail ok mp Z (Few.steps M.holes.card w) K
    (by unfold Few.terminal; positivity :
      (0:ℝ) < Few.terminal w)).trans
    (pairSmall Fintype.card_pos mp lo big ((card_le_univ M.holes).trans_lt big) prod)
  have joint := add_le_add first second
  rw [← forecast_add,show (1:ℝ)/8 + 1/8 = 1/4 by norm_num] at joint
  apply le_trans _ joint
  apply forecast_mono
  intro N
  apply (ListWalk.and_fail _ _).trans
  apply add_le_add le_rfl
  change flag (¬ Append.limit N.holes Z K) ≤ Append.noLimit N.holes Z K
  by_cases h : Append.limit N.holes Z K <;> simp [flag,Append.noLimit,h]

end ModularGame.Long
