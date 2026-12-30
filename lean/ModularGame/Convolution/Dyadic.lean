import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Exact complex dyadics

The scale p is common to both coordinates. It adds under
multiplication and stays fixed under addition and conjugation.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Convolution

def Scaled (p : ℕ) (z : ℂ) :=
  ∃ a b : ℤ, (2:ℝ)^p*z.re=a ∧ (2:ℝ)^p*z.im=b

def coord (s : Bool) (z : ℂ) : ℝ := if s then z.re else z.im
def word (p : ℕ) (s : Bool) (z : ℂ) := ⌊(2:ℝ)^p*coord s z⌋
def pair (p : ℕ) (a b : ℤ) : ℂ := ⟨a/(2:ℝ)^p,b/(2:ℝ)^p⟩
def grid (p : ℕ) (z : ℂ) := pair p (word p true z) (word p false z)

variable {p q t : ℕ} {u z : ℂ}

theorem scaled_pair (p : ℕ) (a b : ℤ) : Scaled p (pair p a b) := by
  refine ⟨a,b,?_,?_⟩ <;> simp only [pair] <;> field_simp

theorem scaled_grid (p : ℕ) (z : ℂ) : Scaled p (grid p z) := scaled_pair _ _ _

theorem scaled_integer (a : ℤ) : Scaled 0 (a:ℂ) := ⟨a,0,by simp,by simp⟩

theorem scaled_zero (p : ℕ) : Scaled p 0 := ⟨0,0,by simp,by simp⟩

theorem scaled_one : Scaled 0 1 := ⟨1,0,by simp,by simp⟩

theorem Scaled.mul (hu : Scaled p u) (hz : Scaled q z) : Scaled (p+q) (u*z) := by
  obtain ⟨a,b,ar,bi⟩ := hu
  obtain ⟨c,d,cr,di⟩ := hz
  refine ⟨a*c-b*d,a*d+b*c,?_,?_⟩
  · rw [Complex.mul_re,pow_add,Int.cast_sub,Int.cast_mul,Int.cast_mul,← ar,← bi,← cr,← di]
    ring
  rw [Complex.mul_im,pow_add,Int.cast_add,Int.cast_mul,Int.cast_mul,← ar,← bi,← cr,← di]
  ring

theorem Scaled.add (hu : Scaled p u) (hz : Scaled p z) : Scaled p (u+z) := by
  obtain ⟨a,b,ar,bi⟩ := hu
  obtain ⟨c,d,cr,di⟩ := hz
  exact ⟨a+c,b+d,by rw [Complex.add_re,Int.cast_add,mul_add,ar,cr],
    by rw [Complex.add_im,Int.cast_add,mul_add,bi,di]⟩

theorem Scaled.conj (hz : Scaled p z) : Scaled p (conj z) := by
  obtain ⟨a,b,ar,bi⟩ := hz
  exact ⟨a,-b,by rw [Complex.conj_re,ar],by rw [Complex.conj_im,mul_neg,bi,Int.cast_neg]⟩

theorem scaled_sum {I : Type*} (S : Finset I) (f : I → ℂ) (h : ∀ i ∈ S, Scaled p (f i)) :
    Scaled p (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact scaled_zero _
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Scaled.read (h : Scaled p z) (s : Bool) :
    (word p s z:ℝ) = (2:ℝ)^p*coord s z := by
  obtain ⟨a,b,ar,bi⟩ := h
  cases s <;> simp [word,coord,ar,bi]

theorem Scaled.exact (h : Scaled p z) : grid p z=z := by
  apply Complex.ext <;> simp only [grid,pair,h.read,coord,ite_true,Bool.false_eq_true,ite_false] <;> field_simp

theorem Scaled.bits (h : Scaled p z) (small : ‖z‖ ≤ 2^t) (s : Bool) :
    (word p s z).natAbs ≤ 2^(p+t) := by
  have ab : |coord s z| ≤ 2^t := by
    cases s
    · exact (Complex.abs_im_le_norm z).trans small
    exact (Complex.abs_re_le_norm z).trans small
  have le : |(word p s z:ℝ)| ≤ 2^(p+t) := by
    rw [h.read,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^p),pow_add]
    exact mul_le_mul_of_nonneg_left ab (by positivity)
  have bound : |word p s z| ≤ (2:ℤ)^(p+t) := by exact_mod_cast le
  rw [← Int.natCast_natAbs] at bound
  exact_mod_cast bound

theorem grid_error (p : ℕ) (z : ℂ) : ‖grid p z-z‖ ≤ 2/(2:ℝ)^p := by
  have one (x : ℝ) : |(⌊2^p*x⌋:ℝ)/2^p-x| ≤ 1/(2:ℝ)^p := by
    rw [abs_le]
    constructor
    · rw [neg_div',le_sub_iff_add_le]
      field_simp
      linarith only [Int.lt_floor_add_one (2^p*x)]
    rw [sub_le_iff_le_add]
    field_simp
    linarith only [Int.floor_le (2^p*x)]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [grid,pair,word,coord,Complex.sub_re,Complex.sub_im,ite_true,Bool.false_eq_true,ite_false]
  rw [show (2:ℝ)/2^p=1/2^p+1/2^p by ring]
  exact add_le_add (one z.re) (one z.im)

end ModularGame.Convolution
