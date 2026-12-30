import ModularGame.Convolution.Identity

/-!
# An explicit precision sufficient for final integer rounding

For group size N ≤ 2^w and integer inputs of magnitude at most
2^a, precision p ≥ 12w+2a+2 suffices. The estimate applies before
division by N. There is only one final rounding.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {h c p a w : ℕ}

theorem triple_bound (L : Ladder G h c) (p : ℕ) (χ : Dual G) (x y z : G) :
    ‖triple (L.matrix p) χ x y z - triple (dft G) χ x y z‖ ≤ 2^(9*h)*eps p := by
  have bound := ((L.matrix_bound p χ z).conj.mul
    ((L.matrix_bound p χ x).mul (L.matrix_bound p χ y))).error
  rw [show 3*h+(3*h+3*h) = 9*h by omega] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) (eps_pos _).le)

theorem sum_error {I : Type*} [Fintype I] {f : I → ℂ}
    (size : Fintype.card I ≤ 2^w) (h : ∀ i, ‖f i‖ ≤ 2^a*eps p) :
    ‖∑ i, f i‖ ≤ 2^(w+a)*eps p := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size)
    (mul_nonneg (by positivity) (eps_pos p).le)

theorem synth_error (L : Ladder G h c) (size : Fintype.card G ≤ 2^w)
    (p : ℕ) {f g : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 2^a) (hg : ∀ x, ‖g x‖ ≤ 2^a)
    (z : G) :
    ‖synth (L.matrix p) f g z-synth (dft G) f g z‖ ≤ 2^(12*w+2*a)*eps p := by
  rw [expand,expand]
  simp only [← sum_sub_distrib]
  have hi : w+(w+(w+(9*h+(a+a)))) ≤ 12*w+2*a := by have := L.height size; omega
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (eps_pos _).le)
  have chars : Fintype.card (Dual G) ≤ 2^w := by simpa only [Dual,AddChar.card_eq] using size
  apply sum_error chars
  intro χ
  apply sum_error size
  intro x
  apply sum_error size
  intro y
  rw [← sub_mul,norm_mul,norm_mul,pow_add]
  have b := mul_le_mul (hf x) (hg y) (norm_nonneg _) (by positivity)
  rw [← pow_add] at b
  exact (mul_le_mul (triple_bound L p χ x y z) b (by positivity)
    (mul_nonneg (by positivity) (eps_pos p).le)).trans_eq (by ring)

def precision (w a : ℕ) := 12*w+2*a+2

theorem sufficient (ok : precision w a ≤ p) : 2^(12*w+2*a)*eps p ≤ (1:ℝ)/4 := by
  have high := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ok
  rw [precision,pow_add] at high
  rw [eps,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [high]

def recover (N : ℕ) (v : ℂ) := ⌊v.re+(1:ℝ)/2⌋ / (N:ℤ)

theorem integer_round {z : ℂ} {n : ℤ} {N : ℕ} (pos : 0 < N)
    (le : ‖z-(((N:ℤ)*n:ℤ):ℂ)‖ ≤ 1/4) : recover N z=n := by
  have close := (Complex.abs_re_le_norm _).trans le
  rw [Complex.sub_re,Complex.intCast_re] at close
  have eq : ⌊z.re+(1:ℝ)/2⌋=(N:ℤ)*n := by
    have := abs_le.mp close
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  rw [recover,eq,Int.mul_ediv_cancel_left _ (by omega)]

def Input (a : ℕ) (f : G → ℤ) := ∀ x, (f x).natAbs ≤ 2^a

omit [AddCommGroup G] [Fintype G] in
theorem Input.bound {f : G → ℤ} (hf : Input a f) (x : G) : Box 0 a (liftInt f x) := by
  refine ⟨scaled_integer _,?_⟩
  have le : |f x| ≤ (2:ℤ)^a := by rw [← Int.natCast_natAbs]; exact_mod_cast hf x
  rw [liftInt,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast le

theorem round (L : Ladder G h c) (size : Fintype.card G ≤ 2^w) (ok : precision w a ≤ p)
    {f g : G → ℤ} (hf : Input a f) (hg : Input a g) (z : G) :
    recover (Fintype.card G) (synth (L.matrix p) (liftInt f) (liftInt g) z)=conv f g z := by
  apply integer_round Fintype.card_pos
  rw [← synthesis_int]
  exact (synth_error L size p (fun x => (hf.bound x).2)
    (fun x => (hg.bound x).2) z).trans (sufficient ok)

end ModularGame.Convolution
