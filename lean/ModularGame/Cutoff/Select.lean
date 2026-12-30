import ModularGame.Cutoff.Node
import ModularGame.Adaptive.Scan

/-!
# Selecting the capped algorithm from the computed histogram

The two integer tests use the output of the bucket scan. The
selected construction will be charged the full scan on every input.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve Adaptive

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w Λ : ℕ}
  {r : Report} {E : Answers I G} {paid : ℕ → ℝ}

def Popular (x : I → G) (w : ℕ) (b : Run (Pair I G)) :=
  ∃ r, frequentTree x w r b.out b.charge

theorem popular (size : Fintype.card I = Fintype.card G) (run : frequentTree x w r E paid) :
    ∃ b, Popular x w b ∧ Same (Sums x) ⟨E,paid⟩ b := by
  refine ⟨⟨E,paid⟩,⟨r,run⟩,?_⟩
  cases run with
  | run _ _ _ act => exact (frequent act size).add (Nat.cast_nonneg _)

/-- Choice of the computation after the scan, excluding the cost of the scan. -/
def Chosen (x : I → G) (w Λ : ℕ) : Run (Pair I G) → Prop :=
  let n := Fintype.card G
  let T := rounded n
  let h := InputScan.run x
  if T ≤ h.j ∧ T * h.s ≤ n then Uniform x w Λ else
  if h.j * h.s ≤ n then Popular x w else Saturated x w

theorem picked (size : Fintype.card I = Fintype.card G) (run : selected x w Λ r E paid) :
    ∃ b, Chosen x w Λ b ∧ Same (Sums x) ⟨E,paid⟩ b := by
  obtain ⟨j,s,_⟩ := InputScan.correct x size
  unfold Chosen
  rw [j,s]
  unfold selected at run
  split at run
  · rename_i h
    rw [ite_eq_left h]
    exact uniform size run
  rename_i h
  rw [ite_eq_right h]
  split at run
  · rename_i h'
    rw [ite_eq_left h']
    exact popular size run
  rename_i h'
  rw [ite_eq_right h']
  exact dense size run

omit [DecidableEq I] in
theorem rate_one (size : Fintype.card I = Fintype.card G) (x : I → G) :
    1 ≤ paperRate x := by
  have ip : 0 < Fintype.card I := by rw [size]; exact Fintype.card_pos
  have gp : 0 < Fintype.card G := Fintype.card_pos
  refine le_min (Real.one_le_rpow (by exact_mod_cast gp) (by norm_num)) (le_min ?_ ?_)
  · exact_mod_cast Adaptive.positive x ip
  apply (one_le_div (support_pos size x)).mpr
  exact_mod_cast support_bound x

/-- The extra fee allows the whole scan and writing a new record for each occurrence. -/
theorem scan_and_write (size : Fintype.card I = Fintype.card G) (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    ((InputScan.run x).work:ℝ) + n ≤ n * paperRate x * (w:ℝ)^5201 := by
  intro n w
  have lo : (65:ℝ) ≤ w := by
    exact_mod_cast (show 65 ≤ w from le_trans (by decide : 65 ≤ 1024) (log_large n))
  have hi : (65:ℝ) ≤ (w:ℝ)^5201 :=
    lo.trans (le_self_pow₀ (le_trans (by norm_num) lo) (by decide))
  have scan : ((InputScan.run x).work:ℝ) ≤ 64 * n := by
    exact_mod_cast (InputScan.correct x size).2.2
  calc
    _ ≤ (n:ℝ) * 1 * 65 := by linarith only [scan]
    _ ≤ (n:ℝ) * paperRate x * (w:ℝ)^5201 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (rate_one size x) (by positivity)) hi
        (by norm_num) (mul_nonneg (by positivity) (zero_le_one.trans (rate_one size x)))

end ModularGame.Cutoff
