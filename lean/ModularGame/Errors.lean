import ModularGame.Exponents

/-!
# Bounding the actual preparation error

The whole interval of support sizes is covered by the same preparation
time. In both regimes the probability of failure is at most one half.
-/
noncomputable section
namespace ModularGame.Few
open Mixing

variable {n L u m d Q R w : ℕ}

theorem cut_error (np : 0 < n) (mp : 0 < m) (size : m*Q ≤ n) (big : m < 2^w) :
    Flow.errorRate n m (steps m w) Q (peak w) ≤ 2 * envelope w * decay w := by
  unfold Flow.errorRate
  rw [bias_decay mp]
  have nn : 0 ≤ decay w := (Real.exp_pos _).le
  have a := mul_le_mul_of_nonneg_right (log_envelope big) nn
  have b := mul_le_mul_of_nonneg_right (one_envelope w) nn
  linarith [peak_decay np size w]

theorem pair_error (np : 0 < n) (mp : 0 < m) (wp : 0 < w)
    (size : m*d ≤ n) (big : n < 2^w) (hm : m < 2^w) :
    Append.errorRate n m d (steps m w) (overlap n m d w) (terminal w) ≤
      3 * envelope w * decay w := by
  unfold Append.errorRate
  rw [bias_decay mp]
  have eq : -((terminal w:ℝ)/2) = -(peak w:ℝ) := by
    unfold terminal peak
    push_cast
    ring
  rw [eq]
  have nn : 0 ≤ decay w := (Real.exp_pos _).le
  have a := mul_le_mul_of_nonneg_right (log_envelope hm) nn
  have b := mul_le_mul_of_nonneg_right (one_envelope w) nn
  have c := mul_le_mul (log_envelope big) (peak_decay np size w)
    (Real.exp_pos _).le (show 0 ≤ envelope w from (Real.exp_pos _).le)
  linarith [overlap_decay np wp m d]

theorem total_error (np : 0 < n) (mp : 0 < m) (wl : 16 ≤ w)
    (size : m*Q ≤ n) (qp : 0 < Q) (sub : d ≤ Q) (big : n < 2^w) :
    Append.totalError n m d w Q (overlap n m d w) (steps m w)
      (peak w) (margin m w) (terminal w) ≤ 1/2 := by
  have hm := ((Nat.le_mul_of_pos_right _ qp).trans size).trans_lt big
  have wp : 0 < w := by omega
  have en : 0 ≤ envelope w := (Real.exp_pos _).le
  have nn : 0 ≤ decay w := (Real.exp_pos _).le
  have eq := log_envelope big
  have cut := cut_error np mp size hm
  have pair := pair_error np mp wp ((Nat.mul_le_mul_left m sub).trans size) big hm
  have spec := spectral_decay mp w
  have x : (w:ℝ)+1 ≤ envelope w := Real.add_one_le_exp _
  have a := mul_le_mul (mul_le_mul x eq (by positivity) en)
    cut (by unfold Flow.errorRate bias; positivity) (by positivity)
  have b := mul_le_mul eq pair (by unfold Append.errorRate bias; positivity) en
  have c := mul_le_mul eq spec (Real.exp_pos _).le en
  have e := mul_le_mul_of_nonneg_right (one_envelope w)
    (show 0 ≤ envelope w ^ 2 * decay w by positivity)
  have f := mul_le_mul_of_nonneg_right (one_envelope w)
    (show 0 ≤ envelope w * decay w by positivity)
  unfold Append.totalError
  linarith only [a,b,c,e,f,tail_product wl]

theorem direct_error (np : 0 < n) (mp : 0 < m) (wl : 16 ≤ w)
    (size : m*Q ≤ n) (qp : 0 < Q) (big : n < 2^w) :
    Direct.totalError n m Q (peak w) (steps m w) (margin m w) ≤ 1/2 := by
  apply le_trans _ (total_error np mp wl size qp le_rfl big)
  unfold Direct.totalError Append.totalError
  apply add_le_add_left
  apply le_add_of_le_of_nonneg
  · have nn : 0 ≤ Flow.errorRate n m (steps m w) Q (peak w) := by
      unfold Flow.errorRate bias
      positivity
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) w])
  · unfold Append.errorRate bias
    positivity

theorem peak_room (wp : 0 < w) : ((3*(4*w+1):ℕ):ℝ) ≤ peak w := by
  exact_mod_cast (show 3*(4*w+1) ≤ peak w by unfold peak; omega)

theorem terminal_room (w : ℕ) : 2*(peak w:ℝ) ≤ terminal w := by
  exact_mod_cast (show 2*peak w ≤ terminal w by unfold terminal peak; omega)

theorem gate_room (rp : 0 < R) (wp : 0 < w) :
    (terminal w:ℝ) + 4*(R:ℝ)*(2*(peak w:ℝ))^3 ≤ gate R w := by
  have a : 1*w^3 ≤ R*w^3 := Nat.mul_le_mul_right _ rp
  have b := Nat.le_self_pow (by decide : 3 ≠ 0) w
  have e : terminal w + 4*R*(2*peak w)^3 ≤ gate R w := by
    unfold terminal peak gate
    linarith
  exact_mod_cast e

end ModularGame.Few
