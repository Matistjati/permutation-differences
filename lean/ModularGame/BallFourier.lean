import ModularGame.WeakMixing
import ModularGame.Balls

/-!
# Large Fourier coefficients force near constancy on balls

A character with squared mean above 1−ε has variance below ε.
Every generator of mass at least 1/K is close to that mean.
Consequently the character is nearly constant on a ball of
differences of radius of order 1/√(Kε).
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G]
  {μ : G → ℝ} {s : ℕ} {S : Finset G} {χ : AddChar G ℂ} {ε K : ℝ}

theorem variance (q : Flow.Kernel s μ) (χ : AddChar G ℂ) :
    ∑ a, μ a*‖χ a-transform μ χ‖^2 = 1 - ‖transform μ χ‖^2 := by
  let z := transform μ χ
  have line (a : G) (_ : a ∈ univ) :
      μ a*‖χ a-z‖^2 = μ a*(1+‖z‖^2) - 2*(((μ a:ℂ)*χ a)*conj z).re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,χ.norm_apply,mul_assoc (μ a:ℂ)]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  change (∑ a, μ a*‖χ a-z‖^2) = 1-‖z‖^2
  rw [sum_congr rfl line,sum_sub_distrib,← sum_mul,q.mass,← mul_sum,
    ← Complex.re_sum,← sum_mul]
  change 1*(1+‖z‖^2)-2*(z*conj z).re=_
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  ring

theorem near_generator (q : Flow.Kernel s μ) (large : 1-ε < ‖transform μ χ‖^2)
    (kp : 0 ≤ K) {a : G} (weight : 1 ≤ K*μ a) :
    ‖χ a-transform μ χ‖ ≤ Real.sqrt (K*ε) := by
  have low : μ a * ‖χ a-transform μ χ‖^2 ≤ 1 - ‖transform μ χ‖^2 := by
    rw [← variance q χ]
    exact single_le_sum (f:=fun i => μ i*‖χ i-transform μ χ‖^2)
      (fun i _ => mul_nonneg (q.nn i) (sq_nonneg _)) (mem_univ a)
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ K*μ a*‖χ a-transform μ χ‖^2 := le_mul_of_one_le_left (sq_nonneg _) weight
    _ ≤ K*ε := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [low,large]) kp

theorem near_difference (q : Flow.Kernel s μ) (large : 1-ε < ‖transform μ χ‖^2)
    (kp : 0 ≤ K) {a b : G} (first : 1 ≤ K*μ a) (last : 1 ≤ K*μ b) :
    ‖χ (a-b)-1‖ ≤ 2*Real.sqrt (K*ε) := by
  have eq : ‖χ (a-b)-1‖ = ‖χ a-χ b‖ := by
    rw [← mul_one ‖χ (a-b)-1‖,← χ.norm_apply b,← norm_mul,sub_mul,one_mul,
      ← χ.map_add_eq_mul,sub_add_cancel]
  rw [eq,two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (transform μ χ) _).trans
  rw [norm_sub_rev (transform μ χ)]
  exact add_le_add (near_generator q large kp first) (near_generator q large kp last)

theorem near_ball (q : Flow.Kernel s μ) (large : 1-ε < ‖transform μ χ‖^2)
    (kp : 0 ≤ K) (mass : ∀ a ∈ S, 1 ≤ K*μ a) {v : G} {r : ℕ}
    (walk : Flow.Ball S r v) :
    ‖χ v - 1‖ ≤ r * (2*Real.sqrt (K*ε)) := by
  induction walk with
  | zero => simp
  | @step r v a b _ ha hb ih =>
    rw [χ.map_add_eq_mul,Nat.cast_succ,add_mul,one_mul]
    have eq : ‖χ v * χ (a-b)-χ v‖ = ‖χ (a-b)-1‖ := by
      rw [show χ v * χ (a-b)-χ v = χ v * (χ (a-b)-1) by ring,
        norm_mul,χ.norm_apply,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (χ v) _).trans
    rw [eq,add_comm]
    exact add_le_add ih (near_difference q large kp (mass _ ha) (mass _ hb))

theorem half_ball (q : Flow.Kernel s μ) (large : 1-ε < ‖transform μ χ‖^2)
    (kp : 0 ≤ K) (ep : 0 ≤ ε) (mass : ∀ a ∈ S, 1 ≤ K*μ a) {r : ℕ}
    (size : 16*(r:ℝ)^2*K*ε ≤ 1) :
    ((Flow.ball S r).card:ℝ)/2 ≤ ‖Endpoints.spectrum (Flow.ball S r) χ‖ := by
  have radius : (r:ℝ)*(2*Real.sqrt (K*ε)) ≤ 1/2 := by
    have le : ((r:ℝ)*(2*Real.sqrt (K*ε)))^2 ≤ (1/2:ℝ)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg kp ep)]
      linarith only [size]
    exact le_of_sq_le_sq le (by norm_num)
  have line (v : G) (hv : v ∈ Flow.ball S r) : (1:ℝ)/2 ≤ (χ v).re := by
    have le := (near_ball q large kp mass (Flow.mem_ball.mp hv)).trans radius
    rw [norm_sub_rev] at le
    have real := (Complex.re_le_norm _).trans le
    rw [Complex.sub_re,Complex.one_re] at real
    linarith
  apply le_trans _ (Complex.re_le_norm _)
  rw [Endpoints.spectrum,Complex.re_sum]
  have low := sum_le_sum line
  rw [sum_const,nsmul_eq_mul,mul_one_div] at low
  exact low

variable [DecidableEq G]

theorem ball_exceptions (q : Flow.Kernel s μ) (kp : 0 ≤ K) (ep : 0 ≤ ε) (es : ε ≤ 1)
    (mass : ∀ a ∈ S, 1 ≤ K*μ a) {r : ℕ} (size : 16*(r:ℝ)^2*K*ε ≤ 1) :
    ∃ E, Weak μ ε E ∧ E.card * (Flow.ball S r).card ≤ 4 * Fintype.card G := by
  classical
  let B := Flow.ball S r
  let E := univ.filter (fun χ => 1-ε < ‖transform μ χ‖^2)
  refine ⟨E,⟨ep,es,fun χ out => le_of_not_gt (fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩))⟩,?_⟩
  have eq (χ : AddChar G ℂ) (hχ : χ ∈ E) :
      ((B.card:ℝ)/2)^2 ≤ ‖Endpoints.spectrum B χ‖^2 :=
    pow_le_pow_left₀ (by positivity) (half_ball q (mem_filter.mp hχ).2 kp ep mass size) _
  have bound := (sum_le_sum eq).trans (sum_le_univ_sum_of_nonneg fun χ =>
    sq_nonneg ‖Endpoints.spectrum B χ‖)
  rw [sum_const,nsmul_eq_mul,Endpoints.parseval_set] at bound
  change E.card * B.card ≤ _
  by_cases zero : B.card = 0
  · simp [zero]
  have bp : (0:ℝ) < B.card := by positivity
  have le : (E.card:ℝ)*B.card ≤ 4*Fintype.card G := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [bound]
  exact_mod_cast le

end ModularGame.Smooth
