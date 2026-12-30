import ModularGame.DenseWindows

/-!
# Charges for the two dense regimes

Each large batch builds B local convolution tables, with a window charge
for each. Each search pays for B part counts and a scan of one part.
-/
noncomputable section
namespace ModularGame.Dense

def batchCap (L r : ℕ) := if L^2 ≤ r then quota (r+L^2) L else L

def charge (n L r d c : ℕ) :=
  if L^2 ≤ r then
    let B := quota (r+L^2) (L^2)
    n + B * windowWidth n r (L^2) + d * (B + quota (L^2) B) + c
  else n + d*L^2 + c

variable {n L r d c : ℕ}

theorem cap_lower (size : CubeScale n L) (r : ℕ) : r ≤ L*batchCap L r := by
  rw [batchCap, mul_comm]
  split
  · have := size.pos
    exact (Nat.le_add_right _ _).trans ((quota_range (by positivity) size.pos).1)
  · rw [← sq]
    omega

private theorem tables (size : CubeScale n L) (large : L^2 ≤ r) (rn : r ≤ n) :
    quota (r+L^2) (L^2) * windowWidth n r (L^2) ≤ 12*n := by
  have pl := size.pos
  have pp : 0 < L^2 := by positivity
  have groups := (quota_range (show 0 < r+L^2 by positivity) pp).2
  have width := (window_width rn large pp).2.2
  let B := quota (r+L^2) (L^2)
  let W := windowWidth n r (L^2)
  have he : B*L^2 ≤ 3*r := by unfold B; omega
  apply Nat.le_of_mul_le_mul_left _ pp
  calc
    _ = B*L^2*W := by unfold B W; ring
    _ ≤ 3*r*W := Nat.mul_le_mul_right _ he
    _ = 3*(r*W) := by ring
    _ ≤ 3*(4*n*L^2) := Nat.mul_le_mul_left _ width
    _ = _ := by ring

private theorem searches (size : CubeScale n L) (rn : r+L^2 ≤ n)
    (cap : d ≤ quota (r+L^2) L) :
    let B := quota (r+L^2) (L^2)
    d * (B + quota (L^2) B) ≤ 22*n := by
  intro B
  have pl := size.pos
  have pp : 0 < L^2 := by positivity
  have pm : 0 < r+L^2 := by positivity
  have lm : L ≤ L^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ pl
  have dl : d*L ≤ 2*(r+L^2) := by
    have := (Nat.mul_le_mul_right L cap).trans (quota_range pm pl).2.le
    omega
  have le : r+L^2 ≤ B*L^2 := (quota_range pm pp).1
  have lt : B*L^2 < r+L^2+L^2 := (quota_range pm pp).2
  have pb : 0 < B := by exact Nat.succ_pos _
  have small : B ≤ 9*L := by
    apply Nat.le_of_mul_le_mul_right _ pp
    have hh := size.upper
    have sp : L^2 ≤ L^3 := Nat.pow_le_pow_right pl (by decide)
    rw [show 9*L*L^2 = 9*L^3 by ring]
    omega
  have db : d ≤ 2*B*L := by
    apply Nat.le_of_mul_le_mul_right _ pl
    exact dl.trans ((Nat.mul_le_mul_left 2 le).trans (le_of_eq (by ring)))
  have a : d*B ≤ 18*n := by
    calc
      _ ≤ d*(9*L) := Nat.mul_le_mul_left _ small
      _ = 9*(d*L) := by ring
      _ ≤ 9*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have b : d * quota (L^2) B ≤ 4*n := by
    have l : d ≤ 2*n := (Nat.le_mul_of_pos_right d pl).trans (by omega)
    apply Nat.le_of_mul_le_mul_right _ pb
    calc
      _ = d*(quota (L^2) B*B) := by ring
      _ ≤ d*(L^2+B) := Nat.mul_le_mul_left _ (quota_range pp pb).2.le
      _ = d*L^2 + d*B := by ring
      _ ≤ (2*B*L)*L^2 + (2*n)*B :=
        Nat.add_le_add (Nat.mul_le_mul_right _ db) (Nat.mul_le_mul_right _ l)
      _ = 2*B*L^3 + (2*n)*B := by ring
      _ ≤ 2*B*n + (2*n)*B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ size.low) _
      _ = _ := by ring
  rw [mul_add]
  omega

theorem charge_le (size : CubeScale n L) (rn : r+L^2 ≤ n)
    (cap : d ≤ batchCap L r) (paths : c ≤ n) : charge n L r d c ≤ 36*n := by
  by_cases large : L^2 ≤ r
  · simp only [batchCap, charge, ite_eq_left large] at cap ⊢
    have a := tables size large (by omega)
    have b := searches size rn cap
    dsimp at b
    omega
  · simp only [batchCap, charge, ite_eq_right large] at cap ⊢
    have h : d*L^2 ≤ n := (Nat.mul_le_mul_right _ cap).trans
      ((le_of_eq (by ring : L*L^2 = L^3)).trans size.low)
    omega

end ModularGame.Dense
