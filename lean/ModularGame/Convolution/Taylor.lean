import ModularGame.Convolution.Angles
import ModularGame.Convolution.Roots
import ModularGame.Convolution.Dyadic

/-!
# Rational Taylor polynomials for the roots of unity

After reducing the integer numerator of the angle, every Taylor
argument has norm at most ten. A linear number of terms in the
requested precision suffices for both π and the complex exponential.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

def expSum (z : ℂ) (n : ℕ) := ∑ i ∈ range n, z^i/(i.factorial:ℂ)

theorem factorial_bound (n : ℕ) : (20:ℝ)^n ≤ 20^20*n.factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases le_total (n+1) 20 with h|h
    · exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (20:ℝ)) h).trans
        (le_mul_of_one_le_right (by positivity)
          (by exact_mod_cast (show 1 ≤ (n+1).factorial from Nat.factorial_pos _)))
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(n+1:ℕ):ℝ),← mul_assoc]
    exact mul_le_mul ih (by exact_mod_cast h) (by norm_num) (by positivity)

theorem exp_error {z : ℂ} (hz : ‖z‖ ≤ 10) {n : ℕ} (hn : 20 ≤ n) :
    ‖Complex.exp z - expSum z n‖ ≤ 2^101/(2:ℝ)^n := by
  have hp : (20:ℝ) ≤ n.succ := by exact_mod_cast (show 20 ≤ n.succ by omega)
  have tail := Complex.exp_bound' (x:=z) (n:=n)
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  apply tail.trans
  rw [le_div_iff₀ (by positivity)]
  have step : (2:ℝ)^n * ‖z‖^n ≤ 2^100*n.factorial := by
    rw [← mul_pow]
    have h : (2:ℝ)*‖z‖ ≤ 20 := by linarith
    exact (pow_le_pow_left₀ (by positivity) h _).trans
      ((factorial_bound _).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  field_simp
  linarith only [step]

def theta (d i : ℕ) (p : ℝ) : ℂ := ↑(2*p*(i/d:ℝ)) * Complex.I

theorem theta_root (d i : ℕ) : Complex.exp (theta d i Real.pi) = ω d^i := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  congr 1
  unfold theta
  push_cast
  ring

theorem theta_norm (d i : ℕ) (p : ℝ) : ‖theta d i p‖ = |2*p*(i/d:ℝ)| := by
  rw [theta,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem theta_error {d i : ℕ} (hi : i < d) (n : ℕ) :
    ‖theta d i (approxPi n) - theta d i Real.pi‖ ≤ 32/(2:ℝ)^n := by
  have ratio : (i:ℝ)/d ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))).mpr
    (by exact_mod_cast hi.le)
  rw [show theta d i (approxPi n) - theta d i Real.pi =
    theta d i (approxPi n-Real.pi) by unfold theta; push_cast; ring,theta_norm,
    abs_mul,abs_mul,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)/d)]
  apply (mul_le_of_le_one_right (by positivity) ratio).trans
  exact (mul_le_mul_of_nonneg_left (pi_error n) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem root_error {d i : ℕ} (hi : i < d) {n : ℕ} (hn : 20 ≤ n) :
    ‖expSum (theta d i (approxPi n)) n - ω d^i‖ ≤ 2^102/(2:ℝ)^n := by
  let z := theta d i Real.pi
  let v := theta d i (approxPi n)
  have one : ‖Complex.exp z‖=1 := Complex.norm_exp_ofReal_mul_I _
  have small : ‖v-z‖ ≤ 1 := (theta_error hi n).trans
    ((div_le_one (by positivity)).mpr (by
      exact (by norm_num : (32:ℝ) ≤ 2^20).trans (pow_le_pow_right₀ (by norm_num) hn)))
  have exact_small : ‖z‖ ≤ 8 := by
    have ratio : (i:ℝ)/d ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))).mpr
      (by exact_mod_cast hi.le)
    rw [theta_norm,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) ratio).trans (by linarith [Real.pi_lt_four])
  have arg : ‖v‖ ≤ 10 := (norm_le_norm_sub_add v z).trans (by linarith)
  have perturb : ‖Complex.exp v-Complex.exp z‖ ≤ 64/(2:ℝ)^n := by
    rw [show Complex.exp v-Complex.exp z = Complex.exp z*(Complex.exp (v-z)-1) by
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one],norm_mul,one,one_mul]
    exact (Complex.norm_exp_sub_one_le small).trans
      ((mul_le_mul_of_nonneg_left (theta_error hi n) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by ring))
  rw [← theta_root]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp v) _).trans
  rw [norm_sub_rev (expSum _ _)]
  apply (add_le_add (exp_error arg hn) perturb).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

def approxRoot (p d i : ℕ) : ℂ :=
  grid (p+2) (expSum (theta d (i%d) (approxPi (p+128))) (p+128))

theorem approxRoot_error (p : ℕ) {d : ℕ} (dp : 0 < d) (i : ℕ) :
    ‖approxRoot p d i - ω d^i‖ ≤ 1/(2:ℝ)^p := by
  unfold approxRoot
  rw [← ω_reduce dp i]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (expSum _ _) _).trans
  apply (add_le_add (grid_error _ _) (root_error (Nat.mod_lt i dp)
    (show 20 ≤ p+128 by omega))).trans
  rw [pow_add,pow_add]
  field_simp
  norm_num

end ModularGame.Convolution
