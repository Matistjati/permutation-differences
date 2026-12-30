import ModularGame.MarkCounts

/-!
# The cost of the new conflicts

The proof clears denominators. At a difference of multiplicity
above twice the mean, the variance pays for the entire contribution.
Below that threshold, the number of marked pairs suffices.
-/
open Finset
noncomputable section
namespace ModularGame.Marks
open Endpoints

theorem split {a d t : ℕ} (le : a ≤ d) :
    a*d + 8*t*d ≤ 2*t*a + 4*d^2 + 4*t^2 := by
  rcases le_total d (2*t) with low | high
  · have am : 2*t*d ≤ t^2 + d^2 := by
      exact_mod_cast (show 2*(t:ℤ)*d ≤ (t:ℤ)^2+(d:ℤ)^2 by
        linarith only [sq_nonneg ((t:ℤ)-d)])
    linarith only [am,Nat.mul_le_mul_right a low]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
    linarith only [Nat.mul_le_mul_right (2*t+j) le,Nat.zero_le (t*a),
      Nat.zero_le (j*t),Nat.zero_le (j^2)]

variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {E H : Finset G} {L : G → Finset G} {b B : ℕ}

theorem variance_bound (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum H χ‖^2 ≤ B)
    (small : ∀ w ∈ E, (L w).card ≤ b) :
    Fintype.card G * (∑ h, (clash E H L h).card) ≤
      2*(E.card*H.card)*(E.card*b) + 4*B*Fintype.card G*E.card := by
  let n := Fintype.card G
  let t := E.card*H.card
  let d (z : G) := (level E H z).card
  let f (z : G) := (marked E H L z).card
  have neg : ∀ χ ≠ 0, ‖Endpoints.spectrum (negative H) χ‖^2 ≤ B := by
    intro χ ne
    rw [spectrum_negative,Complex.norm_conj]
    exact flat χ ne
  have second : n*(∑ z, d z ^ 2) ≤ t^2 + B*(n*E.card) := by
    have h := second_moment neg (Subset.rfl : negative H ⊆ negative H) E
    rw [card_negative,← mul_pow] at h
    exact h
  have mass : ∑ z, d z = t := by
    have h := total E (negative H)
    rw [card_negative] at h
    exact h
  have few : ∑ z, f z ≤ E.card*b := marked_count small H
  have line (z : G) (_ : z ∈ univ) :
      n^2*(f z*d z) + (8*t*n)*d z ≤
        (2*t*n)*f z + (4*n^2)*(d z)^2 + 4*t^2 := by
    have fd : f z ≤ d z := card_le_card (filter_subset _ _)
    have h := split (t:=t) (Nat.mul_le_mul_left n fd)
    linarith only [h]
  have sum := sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum,sum_const,smul_eq_mul,card_univ,mass] at sum
  have total : n*(∑ z, f z*d z) ≤ 2*t*(E.card*b) + 4*B*n*E.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n from Fintype.card_pos)
    change _ ≤ _ + _ + n*(4*t^2) at sum
    linarith only [sum,Nat.mul_le_mul_left (2*t*n) few,Nat.mul_le_mul_left (4*n) second]
  exact (Nat.mul_le_mul_left n (charge E H L)).trans total

theorem survivors (small : ∀ w ∈ E, (L w).card ≤ b) (low : 4*b ≤ H.card) :
    3*(E.card*H.card) ≤ 4*∑ h, (remain E H L h).card := by
  have eq (h : G) (_ : h ∈ univ) :
      (remain E H L h).card + (bad E H L h).card = (eligible E H h).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have size := sum_congr rfl eq
  rw [sum_add_distrib,total] at size
  linarith only [size,losses small H,Nat.mul_le_mul_left E.card low]

end ModularGame.Marks
