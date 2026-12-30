import ModularGame.Random
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases

/-!
# Block parameters and the amortization potential

All size bounds use the integer square root appearing in the block rule.
The potential only uses the real square root for analysis.
-/
noncomputable section
namespace ModularGame

def blockSize (n m : ℕ) := min m (n / m.sqrt)

variable {n m k d : ℕ}

theorem size_two (mn : m ≤ n) (three : 3 ≤ m) : 2 ≤ blockSize n m := by
  apply le_min (by omega)
  rw [Nat.le_div_iff_mul_le (Nat.sqrt_pos.mpr (by omega))]
  by_cases hm : m.sqrt < 2
  · omega
  · have h : 2 * m.sqrt ≤ m.sqrt * m.sqrt := Nat.mul_le_mul_right _ (by omega)
    exact h.trans ((Nat.sqrt_le m).trans mn)

theorem size_le : blockSize n m ≤ m := min_le_left _ _

theorem size_sq (hm : 0 < m) : (blockSize n m)^2 * m ≤ 4 * n^2 := by
  have hr := Nat.sqrt_pos.mpr hm
  have h : blockSize n m * m.sqrt ≤ n := (Nat.le_div_iff_mul_le hr).mp (min_le_right _ _)
  have a : m ≤ (2 * m.sqrt)^2 := by
    refine le_trans (Nat.lt_succ_sqrt m).le ?_
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ (blockSize n m)^2 * (2 * m.sqrt)^2 := Nat.mul_le_mul_left _ a
    _ = 4 * (blockSize n m * m.sqrt)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem size_cube (hm : 0 < m) : (blockSize n m)^3 ≤ 4 * n^2 := by
  rw [pow_succ]
  exact (Nat.mul_le_mul_left _ size_le).trans (size_sq hm)

/-- In the nontruncated regime the floor reduces the scale by a factor at most two. -/
theorem size_lb (hm : 0 < m) (hk : 0 < blockSize n m) (short : blockSize n m ≠ m) :
    n ≤ 2 * blockSize n m * m.sqrt := by
  have h : n / m.sqrt < m := lt_of_not_ge (fun e => short (min_eq_left e))
  rw [blockSize, min_eq_right h.le] at hk ⊢
  have div := (Nat.div_lt_iff_lt_mul (Nat.sqrt_pos.mpr hm)).mp (Nat.lt_succ_self (n / m.sqrt))
  exact div.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem cube_le_exp (d : ℕ) : d^3 ≤ 4 * 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases small : d < 4
    · interval_cases d <;> decide
    · have h : 4 ≤ d := by omega
      have h' : (d+1)^3 ≤ 2 * d^3 := by
        have ha := Nat.mul_le_mul_right (d*d) h
        have hb := Nat.mul_le_mul_right d h
        nlinarith
      rw [pow_succ 2]
      omega

/-- Linear overhead for all prefix queries of one bisection. -/
theorem size_depth (hm : 0 < m) (width : 2^d ≤ 6 * n) :
    blockSize n m * d ≤ 5 * n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ (4*n^2) * (4 * (6*n)) :=
      Nat.mul_le_mul (size_cube hm) ((cube_le_exp d).trans (Nat.mul_le_mul_left _ width))
    _ = 96 * n^3 := by ring
    _ ≤ 125 * n^3 := Nat.mul_le_mul_right _ (by decide)
    _ = (5*n)^3 := by ring

/-- The two terms pay for blocks in the two regimes of the minimum. -/
def potential (n m : ℕ) : ℝ := (n : ℝ) * √(m : ℝ) - (n : ℝ)^2 / m

theorem potential_upper (mn : m ≤ n) : potential n m ≤ (n : ℝ) * √(n : ℝ) := by
  exact (sub_le_self _ (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr mn)) (by positivity))

theorem potential_lower (pos : 0 < m) (lo : √(n : ℝ) ≤ 2 * (m : ℝ)) :
    -(2 * (n : ℝ) * √(n : ℝ)) ≤ potential n m := by
  have h : (n : ℝ)^2 / m ≤ 2 * (n : ℝ) * √(n : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < (m : ℝ))]
    calc
      _ = (n : ℝ) * √(n : ℝ) * √(n : ℝ) := by
        rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity), sq]
      _ ≤ (n : ℝ) * √(n : ℝ) * (2 * m) := mul_le_mul_of_nonneg_left lo (by positivity)
      _ = _ := by ring
  rw [potential]
  linarith [show 0 ≤ (n : ℝ) * √(m : ℝ) by positivity]

theorem sqrt_min (large : n.sqrt < m) : √(n : ℝ) ≤ (m : ℝ) := by
  have h : n ≤ m^2 := (Nat.lt_succ_sqrt n).le.trans (by
    rw [sq]
    exact Nat.mul_le_mul large large)
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, by exact_mod_cast h⟩

private theorem drop_linear {u v z : ℝ} (uz : 0 ≤ z) (hu : 0 < u) (hv : 0 < v)
    (step : u ≤ 4 * (u - v)) : z / u ≤ 16 * (z / v - z / u) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left step uz]

private theorem drop_root {u v z : ℝ} (zu : 0 ≤ z) (hu : 0 < u) (hv : 0 < v)
    (step : z ≤ 8 * (u-v) * √u) : z^2 / u ≤ 16 * (z * √u - z * √v) := by
  have h : u - v ≤ 2 * √u * (√u - √v) := by
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, sq_nonneg (√u - √v)]
  have t : z ≤ 16 * u * (√u - √v) := by
    calc
      _ ≤ _ := step
      _ ≤ 8 * (2 * √u * (√u - √v)) * √u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
      _ = 16 * (√u)^2 * (√u - √v) := by ring
      _ = _ := by rw [Real.sq_sqrt hu.le]
  rw [div_le_iff₀ hu]
  nlinarith [mul_le_mul_of_nonneg_left t zu]

/-- If a block consumes d labels, its potential drop pays n²/m up to a
universal factor. The terminal block can cross the cutoff. -/
theorem potential_step (pos : 0 < m) (hk : 0 < blockSize n m) (lower : blockSize n m ≤ 4*d)
    (upper : 2*d ≤ blockSize n m) :
    (n : ℝ)^2 / m ≤ 16 * (potential n m - potential n (m-d)) := by
  have hm := upper.trans size_le
  have hp : 0 < (m : ℝ) - d := sub_pos.mpr (by exact_mod_cast show d < m by omega)
  have hpm : 0 < (m : ℝ) := by positivity
  have hle : (m : ℝ) - d ≤ m := sub_le_self _ (by positivity)
  rw [potential, potential, Nat.cast_sub (by omega)]
  by_cases e : blockSize n m = m
  · rw [e] at lower
    have low : (m : ℝ) ≤ 4 * ((m : ℝ) - (m-d)) := by
      rw [sub_sub_cancel]
      exact_mod_cast lower
    linarith [drop_linear (sq_nonneg (n : ℝ)) hpm hp low,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Nat.cast_nonneg (α := ℝ) n)]
  · have hl := size_lb pos hk e
    have root : (m.sqrt : ℝ) ≤ √(m : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact_mod_cast Nat.sqrt_le m
    have low : (n : ℝ) ≤ 8 * ((m : ℝ) - (m-d)) * √(m : ℝ) := by
      rw [sub_sub_cancel]
      have hl' : n ≤ 8 * d * m.sqrt := hl.trans (Nat.mul_le_mul_right _ (by omega))
      refine le_trans (by exact_mod_cast hl' : (n : ℝ) ≤ 8 * d * m.sqrt) ?_
      exact mul_le_mul_of_nonneg_left root (by positivity)
    linarith [drop_root (Nat.cast_nonneg (α := ℝ) n) hpm hp low,
      div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) hp hle]

end ModularGame
