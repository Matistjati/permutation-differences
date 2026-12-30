import ModularGame.Convolution.Integer

/-!
# Reading the final coefficients by integer division

The formal algorithm can read an integer coordinate directly from
the dyadic word. The only rounding of data is at this final step.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

def roundedWord (N p : ℕ) (z : ℂ) :=
  ((2*word p true z+(2:ℤ)^p)/(2*2^p)) / (N:ℤ)

theorem floor_div {a c : ℤ} {x : ℝ} (pos : 0<c) (eq : (a:ℝ)=x*c) : ⌊x⌋=a/c := by
  have id := Int.emod_add_mul_ediv a c
  have low := Int.emod_nonneg a pos.ne'
  have high := Int.emod_lt_of_pos a pos
  have left : (a/c)*c ≤ a := by rw [mul_comm]; omega
  have right : a < (a/c+1)*c := by rw [add_mul,mul_comm (a/c),one_mul]; omega
  have pc : 0 < (c:ℝ) := by exact_mod_cast pos
  apply Int.floor_eq_iff.mpr
  constructor
  · apply le_of_mul_le_mul_right _ pc
    rw [← eq]
    exact_mod_cast left
  apply lt_of_mul_lt_mul_right _ pc.le
  rw [← eq]
  exact_mod_cast right

theorem Scaled.rounded {p : ℕ} {z : ℂ} (h : Scaled p z) (N : ℕ) :
    roundedWord N p z=recover N z := by
  unfold roundedWord recover
  congr 1
  symm
  apply floor_div (by positivity)
  push_cast
  rw [h.read]
  simp only [coord,ite_true]
  ring

theorem Box.numerator {p a : ℕ} {z : ℂ} (h : Box p a z) :
    |2*word p true z+(2:ℤ)^p| ≤ 2^(p+a+2) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2),abs_of_pos (by positivity : 0 < (2:ℤ)^p),
    pow_add (2:ℤ) (p+a)]
  have low : |word p true z| ≤ (2:ℤ)^(p+a) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h.bits true
  have high := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (Nat.le_add_right p a)
  linarith only [low,high,show 0 ≤ (2:ℤ)^(p+a) by positivity]

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {h c p w a : ℕ} {f g : G → ℤ}

theorem Ladder.integer_result (L : Ladder G h c) (size : 2*Fintype.card G ≤ 2^w)
    (ok : precision w a ≤ p) (hf : Input a f) (hg : Input a g) (z : G) :
    roundedWord (Fintype.card G) (3*h*den p) ((L.product w p a f g).value z)=conv f g z := by
  rw [((L.product_report size p hf hg).box z).1.rounded]
  exact congrFun (L.correct size ok hf hg) z

end ModularGame.Convolution
