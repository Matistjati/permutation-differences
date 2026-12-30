import ModularGame.Long.PoolSample

/-!
# Simultaneous concentration of the distinct support sample
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long
open Support Samples

theorem Spin.sum {A J : Type*} {valid : A → Prop} (spin : Spin valid)
    (S : Finset J) (u : J → A → ℝ) :
    spin.next (fun a => ∑ j ∈ S, u j a) = ∑ j ∈ S, spin.next (u j) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,spin.moment.constant,mul_zero]
  | @insert j S hj ih => simp only [sum_insert hj,spin.moment.plus,ih]

variable {G I : Type*} [DecidableEq I] {Z : Finset I} {p : ℕ} {Y : I → ℝ}

theorem sample_upper (small : 16*p ≤ Z.card)
    (bound : ∀ i, |Y i| ≤ 1) (low : ∑ i ∈ Z, Y i ≤ (Z.card:ℝ)/16) :
    (samplePool Z p small).next (fun T => flag ((p:ℝ)/4 < ∑ i ∈ T, Y i)) ≤
      Real.exp (-p/4096) := by
  have mgf := deal_mgf (empty_subset Z) (p:=p) (by rwa [card_empty,zero_add]) bound low (-(t*p/4))
  apply le_trans _ (mgf.trans (Real.exp_le_exp.mpr (by
      unfold drift t
      rw [sum_empty]
      linarith only [Nat.cast_nonneg (α:=ℝ) p])))
  apply (samplePool Z p small).moment.mono
  intro T _
  unfold flag
  split
  next h =>
    apply Real.one_le_exp_iff.mpr
    unfold t
    linarith
  exact Real.exp_nonneg _

theorem sample_two (small : 16*p ≤ Z.card)
    (bound : ∀ i, |Y i| ≤ 1) (low : |∑ i ∈ Z, Y i| ≤ (Z.card:ℝ)/16) :
    (samplePool Z p small).next (fun T => flag ((p:ℝ)/4 < |∑ i ∈ T, Y i|)) ≤
      2*Real.exp (-p/4096) := by
  have neg : ∀ i, |-Y i| ≤ 1 := fun i => by rw [abs_neg]; exact bound i
  rw [two_mul]
  apply le_trans _ (add_le_add (sample_upper small bound (abs_le.mp low).2)
    (sample_upper small neg (by rw [sum_neg_distrib]; linarith [(abs_le.mp low).1])))
  rw [← (samplePool Z p small).moment.plus]
  apply (samplePool Z p small).moment.mono
  intro T _
  rw [sum_neg_distrib]
  unfold flag
  split_ifs <;> first | norm_num1; done | skip
  rename_i a b c
  exact (a.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)).elim

variable [Fintype G] [AddCommGroup G]
  {x : I → G} {χ : AddChar G ℂ}

theorem sample_char (small : 16*p ≤ Z.card) (regular : χ ∉ outside x Z) :
    (samplePool Z p small).next (fun T => flag ((p:ℝ)/2 < ‖∑ i ∈ T, χ (x i)‖)) ≤
      4*Real.exp (-p/4096) := by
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
  apply le_trans _ ((add_le_add (sample_two small a ar) (sample_two small b br)).trans_eq (by ring))
  rw [← (samplePool Z p small).moment.plus]
  apply (samplePool Z p small).moment.mono
  intro T _
  have le : ‖∑ i ∈ T, χ (x i)‖ ≤ |∑ i ∈ T, real i| + |∑ i ∈ T, imag i| := by
    unfold real imag
    rw [← Complex.re_sum,← Complex.im_sum]
    exact Complex.norm_le_abs_re_add_abs_im _
  unfold flag
  split_ifs <;> first | norm_num1; done | skip
  linarith

end ModularGame.Long
