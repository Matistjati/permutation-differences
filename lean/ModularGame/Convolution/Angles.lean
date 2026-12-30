import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A finite rational approximation to π

The elementary identity arctan(1/2)+arctan(1/3)=π/4 suffices.
Using a geometric envelope avoids a sign condition on the
arctangent remainder.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

def atanTerm (x : ℝ) (i : ℕ) := (-1)^i*x^(2*i+1)/(↑(2*i+1:ℕ):ℝ)
def atanSum (x : ℝ) (n : ℕ) := ∑ i ∈ range n, atanTerm x i
def approxPi (n : ℕ) := 4*(atanSum (1/2) n + atanSum (1/3) n)

theorem atan_bound {x : ℝ} (hx : ‖x‖ ≤ 1/2) (i : ℕ) :
    ‖atanTerm x i‖ ≤ (1/2:ℝ)^i := by
  have large : 1 ≤ (↑(2*i+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*i+1 by omega)
  rw [atanTerm,norm_div,norm_mul,norm_pow,norm_pow,norm_neg,norm_one,
      one_pow,one_mul,Real.norm_natCast]
  apply (div_le_self (by positivity) large).trans
  apply (pow_le_pow_of_le_one (norm_nonneg _) (by linarith : ‖x‖ ≤ 1)
    (show i ≤ 2*i+1 by omega)).trans
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

theorem atan_error {x : ℝ} (hx : ‖x‖ ≤ 1/2) (n : ℕ) :
    |Real.arctan x - atanSum x n| ≤ 2/2^n := by
  have h : HasSum (atanTerm x) (Real.arctan x) := Real.hasSum_arctan (by linarith)
  have tail := (hasSum_nat_add_iff' n).mpr h
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right ((1/2:ℝ)^n)
  have bound := tail.norm_le_of_bounded geom (fun i => by
    rw [← pow_add]; exact atan_bound hx (i+n))
  rw [Real.norm_eq_abs] at bound
  apply bound.trans_eq
  rw [div_pow,one_pow]
  ring

theorem pi_identity : Real.pi = 4*(Real.arctan (1/2)+Real.arctan (1/3)) := by
  rw [Real.arctan_add (by norm_num),show ((1:ℝ)/2 + 1/3)/(1-1/2*(1/3))=1 by norm_num,
    Real.arctan_one]
  ring

theorem pi_error (n : ℕ) : |Real.pi - approxPi n| ≤ 16/2^n := by
  have a := abs_le.mp (atan_error (x:=1/2) (by norm_num) n)
  have b := abs_le.mp (atan_error (x:=1/3) (by norm_num) n)
  rw [pi_identity,approxPi,abs_le]
  have e : (16:ℝ)/2^n = 8*(2/2^n) := by ring
  rw [e]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

end ModularGame.Convolution
