import ModularGame.Convolution.Fraction
import ModularGame.Convolution.Taylor

/-!
# Polynomial bit bounds before rounding the Taylor values

All denominators below are unreduced. The deliberately loose
bounds make the choices of precision and the number of terms
independent of the numerator of the reduced angle.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

def atanBits (n : ℕ) := (10*n+12)*n
def piBits (n : ℕ) := 2*atanBits n+4
def angleBits (n w : ℕ) := piBits n+2*w+6
def expBits (n t : ℕ) := ((t+1)*n+n*n+2)*n

theorem atan_fraction {x : ℝ} (small : Fraction 2 (x:ℂ)) (n : ℕ) :
    Fraction (atanBits n) (atanSum x n:ℂ) := by
  rw [atanSum,Complex.ofReal_sum]
  apply Fraction.sum (p:=10*n+11)
  intro i hi
  have neg : Fraction 0 (-1) := by simpa using frac_int (-1) (p:=0) (by norm_num)
  have den := frac_inv (2*i+1) (by omega) (p:=2*n+1)
    ((show 2*i+1 < 2^(2*i+1) from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold atanTerm
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_natCast]
  rw [div_eq_mul_inv]
  exact (((neg.pow i).mul (small.pow (2*i+1))).mul den).mono (by omega)

theorem pi_fraction (n : ℕ) : Fraction (piBits n) (approxPi n:ℂ) := by
  have h (x : ℕ) (p : 0 < x) (q : x ≤ 2^2) : Fraction (atanBits n) (atanSum (1/x) n:ℂ) := by
    refine atan_fraction ?_ _
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div]
    exact frac_inv _ p q
  have four : Fraction 2 4 := by simpa using frac_nat 4 (p:=2) (by norm_num)
  unfold approxPi
  rw [Complex.ofReal_mul,Complex.ofReal_add]
  norm_num only [Complex.ofReal_ofNat]
  have a : Fraction (atanBits n) (atanSum (1/2) n:ℂ) := by simpa using h 2 (by decide) (by decide)
  have b : Fraction (atanBits n) (atanSum (1/3) n:ℂ) := by simpa using h 3 (by decide) (by decide)
  exact (four.mul (a.add b)).mono (by unfold piBits; omega)

theorem theta_fraction {d i w : ℕ} (size : d ≤ 2^w) (hi : i < d) (n : ℕ) :
    Fraction (angleBits n w) (theta d i (approxPi n)) := by
  have two : Fraction 1 2 := by simpa using frac_nat 2 (p:=1) (by norm_num)
  have h := (frac_nat i (hi.le.trans size)).mul (frac_inv d (Nat.zero_lt_of_lt hi) size)
  unfold theta
  push_cast
  rw [div_eq_mul_inv]
  exact (((two.mul (pi_fraction _)).mul h).mul frac_I).mono (by unfold angleBits; omega)

theorem fact_bits {i n : ℕ} (h : i ≤ n) : i.factorial ≤ 2^(n*n) := by
  calc
    _ ≤ i^i := Nat.factorial_le_pow _
    _ ≤ (2^n)^i := Nat.pow_le_pow_left (h.trans (show n < 2^n from Nat.lt_two_pow_self).le) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem exp_fraction {t : ℕ} {z : ℂ} (h : Fraction t z) (n : ℕ) :
    Fraction (expBits n t) (expSum z n) := by
  apply Fraction.sum (p:=(t+1)*n+n*n+1)
  intro i hi
  rw [div_eq_mul_inv]
  exact ((h.pow i).mul (frac_inv _ (Nat.factorial_pos i) (fact_bits hi.le))).mono
    (by have := Nat.mul_le_mul_left (t+1) hi.le; omega)

def rootBits (p w : ℕ) := p+2+expBits (p+128) (angleBits (p+128) w)

theorem root_word (p i : ℕ) {d w : ℕ} (dp : 0 < d) (dw : d ≤ 2^w) (s : Bool) :
    ∃ a c : ℤ, 0<c ∧ |a| ≤ 2^rootBits p w ∧ |c| ≤ 2^rootBits p w ∧
      word (p+2) s (approxRoot p d i) = a/c := by
  have h := exp_fraction (theta_fraction dw (Nat.mod_lt i dp) (p+128)) (p+128)
  obtain ⟨a,c,pos,lo,hi,eq⟩ := h.rounded (p+2) s
  refine ⟨a,c,pos,lo,hi.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)),?_⟩
  have id (z : ℂ) : word (p+2) s (grid (p+2) z) = word (p+2) s z := by
    have le := (scaled_grid (p+2) z).read s
    apply Int.cast_injective (α:=ℝ)
    rw [le]
    cases s <;> simp only [coord,grid,pair,Bool.false_eq_true,ite_true,ite_false] <;> field_simp
  rw [approxRoot,id,eq]

end ModularGame.Convolution
