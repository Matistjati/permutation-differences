import ModularGame.Adaptive.Alternatives

/-!
# Choosing among three algorithms from the input counts

The branch is determined by natural-number comparisons. The
guarantee uses the real ratio n/S with no rounding loss.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Adaptive
open Support

variable {I G : Type*} [Fintype I] [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {x : I → G} {w T : ℕ} {P : Algorithm I G} {K : ℝ}

def select (x : I → G) (w T : ℕ) (P : Algorithm I G) : Algorithm I G :=
  if T ≤ J x ∧ T*support x ≤ Fintype.card G then P else
  if J x*support x ≤ Fintype.card G then Frequent x w else Dense x w

def rate (x : I → G) (T : ℕ) : ℝ :=
  min (T:ℝ) (min (J x:ℝ) ((Fintype.card G:ℝ)/support x))

theorem combined (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w)
    (base : Result x P (Fintype.card G*(T:ℝ)*K)) :
    Result x (select x w T P) (Fintype.card G*rate x T*max K (overhead w)) := by
  let n := Fintype.card G
  let r := (n:ℝ)/support x
  have pos := support_pos size x
  have rnn : 0 ≤ r := by unfold r; positivity
  have le (j : ℕ) : (j:ℝ) ≤ r ↔ j*support x ≤ n := by
    unfold r
    rw [le_div_iff₀ pos]
    exact_mod_cast Iff.rfl
  unfold select rate
  split
  next good =>
    have a : (T:ℝ) ≤ J x := Nat.cast_le.mpr good.1
    rw [min_eq_left (le_min a ((le T).mpr good.2))]
    exact base.mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  next other =>
    split
    next many =>
      have lt : J x ≤ T := le_of_not_ge (fun h => other ⟨h,(Nat.mul_le_mul_right _ h).trans many⟩)
      rw [min_eq_left ((le (J x)).mpr many),min_eq_right (Nat.cast_le.mpr lt)]
      exact (frequent size zero big).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    next few =>
      have above : r ≤ J x := le_of_not_ge (fun h => few ((le _).mp h))
      have low : r ≤ T := le_of_not_ge (fun h => other
        ⟨Nat.cast_le.mp (h.trans above),(le _).mp h⟩)
      rw [min_eq_right above,min_eq_right low]
      exact (dense size zero big lo).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end ModularGame.Adaptive
