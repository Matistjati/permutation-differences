import ModularGame.Partial.Main
import ModularGame.Hierarchy.Main

/-!
# Comparing the expected charges of the two branches
-/
open Finset
noncomputable section
namespace ModularGame.Expected

variable {n w L S : ℕ} {c : ℝ}

def tail (n L : ℕ) := min n (2*L)

def budget (n L w : ℕ) := 2^75 * n * L * w^6

theorem frequent_bound (lo : 16 ≤ w) :
    Hierarchy.budget n L w ≤ budget n L w := by
  have high := Nat.pow_le_pow_left (by omega : w+2 ≤ 2*w) 6
  rw [mul_pow] at high
  unfold Hierarchy.budget budget
  linarith only [Nat.mul_le_mul_left (1024*n*L) high,Nat.zero_le (n*L*w^6)]

theorem setting (np : 0 < n) (lp : 0 < L) (big : n < 2^w) (lo : 16 ≤ w)
    (pop : S ≤ n) (many : n ≤ 2*S) :
    Partial.Setting n S w (min (L^2) S) L (tail n L) := by
  have sp : 0 < S := by omega
  refine ⟨big,lo,pop,lt_min (by positivity) sp,min_le_right _ _,lp,
    lt_min np (by positivity),?_⟩
  unfold tail
  rcases le_total n (2*L) with small|large
  · rw [min_eq_left small]
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
      (Nat.mul_le_mul_right S (Nat.le_mul_of_pos_right _ lp))
  rw [min_eq_right large]
  apply (Nat.mul_le_mul_left n (min_le_left _ _)).trans
  linarith only [Nat.mul_le_mul_right (L^2) many]

theorem partial_bound (np : 0 < n) (lo : 16 ≤ w) (many : n ≤ 2*S)
    (charge : c*S ≤ Partial.budget n w L) :
    c + (↑(tail n L*n:ℕ):ℝ) ≤ budget n L w := by
  have wp : 0 < w := by omega
  have le : c ≤ (↑(2^74*n*L*w^5:ℕ):ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < S by exact_mod_cast (by omega : 0 < S))
    apply charge.trans
    exact_mod_cast (show Partial.budget n w L ≤ 2^74*n*L*w^5*S by
      unfold Partial.budget
      linarith only [Nat.mul_le_mul_left (2^73*n*L*w^5) many])
  apply (add_le_add le le_rfl).trans
  exact_mod_cast (show 2^74*n*L*w^5 + tail n L*n ≤ budget n L w by
    have low := Nat.le_mul_of_pos_right (n*L) (pow_pos wp 6)
    have high := Nat.mul_le_mul_left (n*L) (Nat.pow_le_pow_right wp (by decide : 5 ≤ 6))
    have cap : tail n L ≤ 2*L := min_le_right _ _
    unfold budget
    linarith only [low,high,Nat.mul_le_mul_right n cap,Nat.zero_le (n*L*w^6)])

end ModularGame.Expected
