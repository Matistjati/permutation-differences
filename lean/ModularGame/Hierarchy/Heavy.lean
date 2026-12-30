import ModularGame.Hierarchy.Abundance

/-!
# Sampling a common level

All probability inequalities are integer counts, with the number
of possible inspection tickets kept explicit. We first discard
blocks too light for their inspection probability, then charge
each remaining visit separately.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

variable {ι : Type*} {n L J r e b T z : ℕ}

def heavy (n L J e b w : ℕ) := 0 < w ∧ e*b ≤ 48*J*n*L*w

instance (n L J e b w : ℕ) : Decidable (heavy n L J e b w) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem heavy_mass (P : Finset ι) (w : ι → ℕ) (np : 0 < n) (lp : 0 < L)
    (abundant : 2*n*e ≤ 3*T*L) (few : P.card * b ≤ 4*n*n)
    (many : T ≤ 2*J*∑ j ∈ P, w j) :
    T ≤ 4*J*∑ j ∈ P with heavy n L J e b (w j), w j := by
  classical
  let H := P.filter (fun j => heavy n L J e b (w j))
  have sub : H ⊆ P := filter_subset _ _
  have small (j : ι) (hj : j ∈ P \ H) : 48*J*n*L*w j ≤ e*b := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hj
    by_cases zero : w j = 0
    · simp [zero]
    exact le_of_not_ge (fun ge => out (mem_filter.mpr ⟨mem,Nat.pos_of_ne_zero zero,ge⟩))
  have low : 8*J*(∑ j ∈ P \ H, w j) ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*n*L by positivity)
    calc
      _ = 48*J*n*L*∑ j ∈ P \ H, w j := by ring
      _ ≤ ∑ _ ∈ P \ H, e*b := by rw [mul_sum]; exact sum_le_sum small
      _ = (P \ H).card * b * e := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ 4*n*n*e :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans few)
      _ = 2*n*(2*n*e) := by ring
      _ ≤ 2*n*(3*T*L) := Nat.mul_le_mul_left _ abundant
      _ = _ := by ring
  rw [← sum_sdiff sub] at many
  change T ≤ 4*J*∑ j ∈ H,w j
  linarith

theorem heavy_ticket {w : ℕ} (big : heavy n L J e b w) (jp : 0 < J)
    (rp : 0 < r) (cap : e ≤ 3*L*r) (size : b ≤ 4*n) (z : ℕ) :
    e*b*z ≤ 48*J*min (e*b*z) (n*L*z)*min w r := by
  have large : e*b ≤ 48*J*n*L*r := by
    calc
      _ ≤ 3*L*r*(4*n) := Nat.mul_le_mul cap size
      _ = 12*n*L*r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by omega)))
  rcases le_total (e*b*z) (n*L*z) with le|le
  · rw [min_eq_left le]
    have pos := big.1
    exact (Nat.le_mul_of_pos_left _ (show 0 < 48*J by positivity)).trans
      (Nat.le_mul_of_pos_right _ (lt_min pos rp))
  rw [min_eq_right le]
  have threshold : e*b ≤ 48*J*n*L*min w r := by
    rcases le_total w r with wr|rw
    · rw [min_eq_left wr]; exact big.2
    rw [min_eq_right rw]; exact large
  apply (Nat.mul_le_mul_right z threshold).trans
  exact le_of_eq (by ring)

theorem weighted_gain (P : Finset ι) (w : ι → ℕ) (np : 0 < n) (lp : 0 < L)
    (jp : 0 < J) (rp : 0 < r) (cap : e ≤ 3*L*r) (size : b ≤ 4*n)
    (abundant : 2*n*e ≤ 3*T*L) (few : P.card * b ≤ 4*n*n)
    (many : T ≤ 2*J*∑ j ∈ P, w j) (z : ℕ) :
    T*(e*b*z) ≤ 192*J^2*min (e*b*z) (n*L*z)*∑ j ∈ P, w j * min (w j) r := by
  let H := P.filter (fun j => heavy n L J e b (w j))
  let q := min (e*b*z) (n*L*z)
  have line (j : ι) (hj : j ∈ H) : w j * (e*b*z) ≤ 48*J*q*(w j * min (w j) r) := by
    have le := heavy_ticket (mem_filter.mp hj).2 jp rp cap size z
    apply (Nat.mul_le_mul_left (w j) le).trans
    unfold q
    exact le_of_eq (by ring)
  calc
    _ ≤ 4*J*(∑ j ∈ H, w j)*(e*b*z) :=
      Nat.mul_le_mul_right _ (heavy_mass P w np lp abundant few many)
    _ = 4*J*(∑ j ∈ H, w j * (e*b*z)) := by rw [← sum_mul,mul_assoc]
    _ ≤ 4*J*(∑ j ∈ H, 48*J*q*(w j * min (w j) r)) :=
      Nat.mul_le_mul_left _ (sum_le_sum line)
    _ = 192*J^2*q*∑ j ∈ H, w j * min (w j) r := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))

end ModularGame.Hierarchy
