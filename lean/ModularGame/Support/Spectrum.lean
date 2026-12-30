import ModularGame.Support.Tail

/-!
# Simultaneous Fourier control of a pool

Uniformity on currently assigned reference occurrences suffices.
The spectrum of the reference set determines one fixed exceptional
set valid through the entire sampling process.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m d : ℕ} {eval : Law I G} {c : ℝ} {Y : I → ℝ} {χ : AddChar G ℂ}

def outside (x : I → G) (Z : Finset I) :=
  univ.filter (fun χ : AddChar G ℂ => (Z.card:ℝ)/16 < ‖∑ i ∈ Z, χ (x i)‖)

def Good (x : I → G) (Z T : Finset I) :=
  ∀ χ ∉ outside x Z, ‖∑ i ∈ T, χ (x i)‖ ≤ (T.card:ℝ)/2

def failure (x : I → G) (Z : Finset I) : Test I G :=
  fun _ T => if Good x Z T then 0 else 1

def upper (Y : I → ℝ) (d : ℕ) : Test I G :=
  fun _ T => if (d:ℝ)/4 < ∑ i ∈ T, Y i then 1 else 0

def two (Y : I → ℝ) (d : ℕ) : Test I G :=
  fun N T => upper Y d N T + upper (fun i => -Y i) d N T

def rare (x : I → G) (d : ℕ) (χ : AddChar G ℂ) : Test I G :=
  fun _ T => if (d:ℝ)/2 < ‖∑ i ∈ T, χ (x i)‖ then 1 else 0

theorem Sampling.two (run : Sampling x Z m M ∅ d eval c)
    (size : Fintype.card I = Fintype.card G) (small : 16*m ≤ Z.card) (mp : 0 < m)
    (bounded : ∀ i, |Y i| ≤ 1) (low : |∑ i ∈ Z, Y i| ≤ (Z.card:ℝ)/16) :
    eval (Support.two Y d) ≤ 2*Real.exp (-d/4096) := by
  unfold Support.two
  rw [run.add,two_mul]
  have neg : ∀ i, |-Y i| ≤ 1 := fun i => by rw [abs_neg]; exact bounded i
  exact add_le_add (run.tail size small mp bounded (abs_le.mp low).2)
    (run.tail size small mp neg (by rw [sum_neg_distrib]; linarith [(abs_le.mp low).1]))

theorem Sampling.rare (run : Sampling x Z m M ∅ d eval c)
    (size : Fintype.card I = Fintype.card G) (small : 16*m ≤ Z.card) (mp : 0 < m)
    (regular : χ ∉ outside x Z) :
    eval (Support.rare x d χ) ≤ 4*Real.exp (-d/4096) := by
  let real (i : I) := (χ (x i)).re
  let imag (i : I) := (χ (x i)).im
  have cap : ‖∑ i ∈ Z, χ (x i)‖ ≤ (Z.card:ℝ)/16 :=
    le_of_not_gt (fun h => regular (mem_filter.mpr ⟨mem_univ _,h⟩))
  have a : ∀ i, |real i| ≤ 1 := fun i =>
    (Complex.abs_re_le_norm _).trans (χ.norm_apply _).le
  have b : ∀ i, |imag i| ≤ 1 := fun i =>
    (Complex.abs_im_le_norm _).trans (χ.norm_apply _).le
  have ar : |∑ i ∈ Z, real i| ≤ (Z.card:ℝ)/16 := by
    unfold real
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans cap
  have br : |∑ i ∈ Z, imag i| ≤ (Z.card:ℝ)/16 := by
    unfold imag
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans cap
  have line (N : Matching I G) (T : Finset I) :
      Support.rare x d χ N T ≤ Support.two real d N T + Support.two imag d N T := by
    have le : ‖∑ i ∈ T, χ (x i)‖ ≤ |∑ i ∈ T, real i| + |∑ i ∈ T, imag i| := by
      unfold real imag
      rw [← Complex.re_sum,← Complex.im_sum]
      exact Complex.norm_le_abs_re_add_abs_im _
    simp only [Support.rare,Support.two,upper,sum_neg_distrib]
    split_ifs <;> first | norm_num1; done | skip
    rename_i large r s t u
    have one : |∑ i ∈ T,real i| ≤ (d:ℝ)/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    have two : |∑ i ∈ T,imag i| ≤ (d:ℝ)/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  apply (run.mono (fun N T _ _ => line N T)).trans
  rw [run.add]
  linarith only [run.two size small mp a ar,run.two size small mp b br]

theorem Sampling.failure (run : Sampling x Z m M ∅ d eval c)
    (size : Fintype.card I = Fintype.card G) (small : 16*m ≤ Z.card) (mp : 0 < m) :
    eval (Support.failure x Z) ≤ 4*Fintype.card G*Real.exp (-d/4096) := by
  let U := (outside x Z)ᶜ
  have line (N : Matching I G) (T : Finset I) (_ : Held x Z m N T) (sz : T.card = (∅ : Finset I).card+d) :
      Support.failure x Z N T ≤ ∑ χ ∈ U, Support.rare x d χ N T := by
    have nn (χ : AddChar G ℂ) (_ : χ ∈ U) : 0 ≤ Support.rare x d χ N T := by
      unfold Support.rare
      split <;> norm_num
    unfold Support.failure
    split
    · exact sum_nonneg nn
    next bad =>
      unfold Good at bad
      push Not at bad
      obtain ⟨χ,out,large⟩ := bad
      rw [sz,card_empty,zero_add] at large
      apply le_trans _ (single_le_sum nn (mem_compl.mpr out))
      rw [Support.rare,ite_eq_left large]
  apply (run.mono line).trans
  rw [run.sum]
  apply (sum_le_sum (s:=U) fun χ hχ => run.rare size small mp (mem_compl.mp hχ)).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (U.card:ℝ)]
  have le : U.card ≤ Fintype.card G := by
    apply (card_le_univ U).trans
    rw [AddChar.card_eq]
  gcongr

end ModularGame.Support
