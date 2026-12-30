import ModularGame.AppendBound

/-!
# Simultaneous overlap control for appended labels

Use the weighted difference estimate with the indicators of all
translates of D after deleting zero. These tests are chosen before
the randomization of the holes.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Mixing
variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {D H : Finset G} {x : I → G} {M : Matching I G} {C : ℝ} {K : ℕ}

open scoped Classical in
def noLimit (H D : Finset G) (K : ℕ) : ℝ :=
  if limit H D K then 0 else 1

def errorRate (n m d j K : ℕ) (C : ℝ) :=
  bias m j + (Real.exp (-(K:ℝ)/C + j*j*(4 * (d / (n:ℝ))/C)) +
    n * Real.exp (-(C/2) + j * (2 * (d / (n:ℝ)))))

def high (D : Finset G) (K : ℕ) (v : G) (N : Matching I G) : ℝ :=
  if (K:ℝ) ≤ ∑ z ∈ (D.image (fun z => v+z)).erase 0, (overlap N.holes z:ℝ) then 1 else 0

theorem limit_union (N : Matching I G) (D : Finset G) (K : ℕ) :
    noLimit N.holes D K ≤ ∑ v, high D K v N := by
  have nn (v : G) (_ : v ∈ univ) : 0 ≤ high D K v N := by
    unfold high
    split <;> norm_num
  unfold noLimit
  split
  next => exact sum_nonneg nn
  next bad =>
    unfold limit at bad
    push Not at bad
    obtain ⟨v,hv⟩ := bad
    rw [translate_sum] at hv
    have e : high D K v N = 1 := by
      unfold high
      rw [ite_eq_left (by exact_mod_cast hv.le)]
    exact (le_of_eq e.symm).trans (single_le_sum nn (mem_univ v))

theorem error_mono {d e : ℕ} (de : d ≤ e) (n m j K : ℕ) (cp : 0 < C) :
    errorRate n m d j K C ≤ errorRate n m e j K C := by
  have h := div_le_div_of_nonneg_right (Nat.cast_le.mpr de) (Nat.cast_nonneg (α:=ℝ) n)
  unfold errorRate
  apply add_le_add le_rfl
  apply add_le_add
  · apply Real.exp_le_exp.mpr
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) cp.le
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem limit_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (D : Finset G) (j K : ℕ) (cp : 0 < C) :
    forecast x (fun N => noLimit N.holes D K) j M ≤
      Fintype.card G * errorRate (Fintype.card G) M.holes.card D.card j K C := by
  have each (v : G) (_ : v ∈ univ) :
      forecast x (high D K v) j M ≤ errorRate (Fintype.card G) M.holes.card D.card j K C := by
    let A := (D.image (fun z => v+z)).erase 0
    have le : A.card ≤ D.card := (card_le_card (erase_subset _ _)).trans card_image_le
    exact (difference_set ok pos A (notMem_erase _ _) cp K j).trans (error_mono le _ _ _ _ cp)
  apply (forecast_mono x (fun N => limit_union N D K) M j).trans
  rw [forecast_sum]
  simpa only [nsmul_eq_mul,card_univ] using sum_le_card_nsmul _ _ _ each

end ModularGame.Append
