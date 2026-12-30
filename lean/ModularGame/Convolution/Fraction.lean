import ModularGame.Convolution.Dyadic

/-!
# Bit sizes for the rational operations in root preparation

A rational complex number is stored as two signed numerators and
one positive denominator. Bounds concern these unreduced integers,
so the estimates do not require a greatest-common-divisor algorithm.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

def Fraction (p : ℕ) (z : ℂ) :=
  ∃ a b c : ℤ, 0<c ∧ |a| ≤ 2^p ∧ |b| ≤ 2^p ∧ |c| ≤ 2^p ∧
    (c:ℝ)*z.re = a ∧ (c:ℝ)*z.im = b

variable {p q : ℕ} {u z : ℂ}

theorem frac_int (a : ℤ) (small : |a| ≤ 2^p) : Fraction p (a:ℂ) :=
  ⟨a,0,1,by norm_num,small,by simp,
    by simpa using (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n:=p)),by simp,by simp⟩

theorem frac_nat (a : ℕ) (small : a ≤ 2^p) : Fraction p (a:ℂ) := by
  simpa using frac_int (a:ℤ) (p:=p) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast small)

theorem frac_inv (a : ℕ) (pos : 0 < a) (small : a ≤ 2^p) : Fraction p ((a:ℂ)⁻¹) := by
  have ne : (a:ℝ) ≠ 0 := (Nat.cast_pos.mpr pos).ne'
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
  refine ⟨1,0,a,by positivity,?_,?_,?_,?_,?_⟩
  · simpa using (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n:=p))
  · simp
  · rw [abs_of_nonneg (by positivity)]; exact_mod_cast small
  · simp [ne]
  simp

theorem frac_zero : Fraction 0 0 := ⟨0,0,1,by norm_num⟩
theorem frac_one : Fraction 0 1 := ⟨1,0,1,by norm_num⟩
theorem frac_I : Fraction 0 Complex.I := ⟨0,1,1,by norm_num⟩

namespace Fraction

theorem mono (h : Fraction p z) (le : p ≤ q) : Fraction q z := by
  have pow := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) le
  obtain ⟨a,b,c,pos,r,i,m,e,f⟩ := h
  exact ⟨a,b,c,pos,r.trans pow,i.trans pow,m.trans pow,e,f⟩

private theorem product {a c : ℤ} (ha : |a| ≤ 2^p) (hc : |c| ≤ 2^q) :
    |a*c| ≤ 2^(p+q) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul ha hc (abs_nonneg _) (by positivity)

private theorem addbits {a b : ℤ} (ha : |a| ≤ 2^p) (hb : |b| ≤ 2^p) :
    |a+b| ≤ 2^(p+1) := by
  rw [pow_succ,mul_two]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private theorem denom {a c : ℤ} (ha : |a| ≤ 2^p) (hc : |c| ≤ 2^q) :
    |a*c| ≤ 2^(p+q+1) := (product ha hc).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

theorem add (hu : Fraction p u) (hz : Fraction q z) : Fraction (p+q+1) (u+z) := by
  obtain ⟨a,b,c,pos,r,i,m,e,f⟩ := hu
  obtain ⟨a',b',c',pos',r',i',m',e',f'⟩ := hz
  refine ⟨a*c'+c*a',b*c'+c*b',c*c',mul_pos pos pos',addbits (product r m') (product m r'),
    addbits (product i m') (product m i'),denom m m',?_,?_⟩
  · rw [Complex.add_re,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,← e,← e']
    ring
  rw [Complex.add_im,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,← f,← f']
  ring

theorem mul (hu : Fraction p u) (hz : Fraction q z) : Fraction (p+q+1) (u*z) := by
  obtain ⟨a,b,c,pos,r,i,m,e,f⟩ := hu
  obtain ⟨a',b',c',pos',r',i',m',e',f'⟩ := hz
  refine ⟨a*a'-b*b',a*b'+b*a',c*c',mul_pos pos pos',?_,
    addbits (product r i') (product i r'),denom m m',?_,?_⟩
  · rw [sub_eq_add_neg]
    exact addbits (product r r') (by rw [abs_neg]; exact product i i')
  · rw [Complex.mul_re,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,← e,← e',← f,← f']
    ring
  rw [Complex.mul_im,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,← e,← e',← f,← f']
  ring

theorem pow (h : Fraction p z) (n : ℕ) : Fraction ((p+1)*n) (z^n) := by
  induction n with
  | zero => rw [pow_zero,mul_zero]; exact frac_one
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (by rw [Nat.mul_succ]; omega)

theorem sum {f : ℕ → ℂ} {n : ℕ} (h : ∀ i < n, Fraction p (f i)) :
    Fraction ((p+1)*n) (∑ i ∈ range n, f i) := by
  induction n with
  | zero => rw [range_zero,sum_empty,mul_zero]; exact frac_zero
  | succ n ih =>
    rw [sum_range_succ]
    exact ((ih (fun i hi => h i (by omega))).add (h n (by omega))).mono
      (by rw [Nat.mul_succ]; omega)

theorem rounded (h : Fraction p z) (t : ℕ) (s : Bool) :
    ∃ a c : ℤ, 0<c ∧ |a| ≤ 2^(t+p) ∧ |c| ≤ 2^p ∧ word t s z = a/c := by
  obtain ⟨a,b,c,pos,r,i,m,e,f⟩ := h
  let v := if s then a else b
  have small : |v| ≤ 2^p := by unfold v; split <;> assumption
  have scaled : (c:ℝ)*coord s z=v := by cases s <;> simp [coord,v,e,f]
  have pc : 0<(c:ℝ) := by exact_mod_cast pos
  refine ⟨(2:ℤ)^t*v,c,pos,?_,m,?_⟩
  · exact product (by rw [abs_of_pos (by positivity)]) small
  let y := (2:ℤ)^t*v
  have eq : ((y:ℤ):ℝ) = ((2:ℝ)^t*coord s z)*c := by
    unfold y
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← scaled]
    ring
  have id := Int.emod_add_mul_ediv y c
  have low := Int.emod_nonneg y pos.ne'
  have high := Int.emod_lt_of_pos y pos
  have left : (y/c)*c ≤ y := by rw [mul_comm]; omega
  have right : y < (y/c+1)*c := by rw [add_mul,mul_comm (y/c),one_mul]; omega
  apply Int.floor_eq_iff.mpr
  constructor
  · apply le_of_mul_le_mul_right _ pc
    rw [← eq]
    exact_mod_cast left
  apply lt_of_mul_lt_mul_right _ pc.le
  rw [← eq]
  exact_mod_cast right

end Fraction
end ModularGame.Convolution
