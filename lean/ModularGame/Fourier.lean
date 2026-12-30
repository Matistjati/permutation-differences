import ModularGame.Axes
import ModularGame.Mixing
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# A finite Parseval bound for packing endpoints

The transform is the unnormalized character sum. The second moment
identity follows from character orthogonality by expanding the square
and counting equal labels in a finite indexed family.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Endpoints
variable {G α : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {E H U : Finset G}

def spectrum (E : Finset G) (χ : AddChar G ℂ) := ∑ x ∈ E, χ x

omit [DecidableEq G] in
theorem cross (χ : AddChar G ℂ) (x y : G) : χ x * conj (χ y) = χ (x-y) := by
  calc
    _ = χ (x-y) * χ y * conj (χ y) := by rw [← χ.map_add_eq_mul,sub_add_cancel]
    _ = _ := by
      rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,χ.norm_apply]
      simp

omit [DecidableEq G] in
theorem square_sum (S : Finset α) (f : α → G) (χ : AddChar G ℂ) :
    ((‖∑ x ∈ S, χ (f x)‖^2 : ℝ) : ℂ) = ∑ x ∈ S, ∑ y ∈ S, χ (f x - f y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum,cross]

theorem equal_pairs (S : Finset α) (f : α → G) :
    ∑ x ∈ S, ∑ y ∈ S, (if f x - f y = 0 then (Fintype.card G:ℂ) else 0) =
      Fintype.card G * ∑ h : G, (((S.filter (fun x => f x = h)).card:ℂ)^2) := by
  let d (h : G) := ((S.filter (fun x => f x = h)).card:ℂ)
  have line (x : α) : ∑ y ∈ S, (if f x - f y = 0 then (Fintype.card G:ℂ) else 0) =
      (Fintype.card G:ℂ) * d (f x) := by
    have e (y : α) : f x - f y = 0 ↔ f y = f x := sub_eq_zero.trans eq_comm
    simp only [e, ← sum_filter,sum_const,nsmul_eq_mul,d]
    ring
  have count (h : G) :
      ∑ x ∈ S.filter (fun x => f x = h), d (f x) = d h ^ 2 := by
    rw [sum_congr rfl (g:=fun _ => d h) (fun x hx => congrArg d (mem_filter.mp hx).2),
      sum_const,nsmul_eq_mul,sq]
  simp only [line,← mul_sum]
  rw [← sum_fiberwise S f (fun x => d (f x))]
  simp only [count]
  rfl

theorem parseval (S : Finset α) (f : α → G) :
    ∑ χ : AddChar G ℂ, ‖∑ x ∈ S, χ (f x)‖^2 =
      Fintype.card G * ∑ h : G, (((S.filter (fun x => f x = h)).card:ℝ)^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,square_sum]
  rw [sum_comm]
  apply Eq.trans _ (by simpa only [Complex.ofReal_pow,Complex.ofReal_natCast] using equal_pairs S f)
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => AddChar.sum_apply_eq_ite (f x-f y))

theorem parseval_set (S : Finset G) :
    ∑ χ : AddChar G ℂ, ‖spectrum S χ‖^2 = Fintype.card G * (S.card:ℝ) := by
  have e : ∑ h : G, (((S.filter (fun x => x = h)).card:ℝ)^2) = S.card := by
    have b (h : G) :
        ((S.filter (fun x => x = h)).card:ℝ)^2 = if h ∈ S then 1 else 0 := by
      by_cases hh : h ∈ S <;> simp [Finset.filter_eq',hh]
    simp only [b,sum_boole]
    simp
  simpa only [spectrum,e] using parseval S (fun x => x)

theorem parseval_pairs (E H : Finset G) :
    ∑ χ : AddChar G ℂ, ‖spectrum E χ‖^2 * ‖spectrum H χ‖^2 =
      Fintype.card G * ∑ h : G, ((eligible E H h).card:ℝ)^2 := by
  have pair (χ : AddChar G ℂ) :
      ∑ p ∈ E ×ˢ H, χ (p.1+p.2) = spectrum E χ * spectrum H χ := by
    rw [sum_product,spectrum,spectrum,sum_mul]
    simp only [χ.map_add_eq_mul,mul_sum]
  simpa only [pair,norm_mul,mul_pow,fiber] using parseval (E ×ˢ H) (fun p => p.1+p.2)

omit [DecidableEq G] [Fintype G] in
theorem main_term (E : Finset G) : ‖spectrum E 0‖^2 = (E.card:ℝ)^2 := by
  simp [spectrum]

/-- A flat spectrum implies the second-moment bound for each resource.
Everything in the conclusion is a natural number. -/
theorem second_moment {B : ℕ} (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ B)
    (sub : U ⊆ H) (E : Finset G) :
    Fintype.card G * (∑ h, (eligible E U h).card^2) ≤
      E.card^2 * H.card^2 + B * (Fintype.card G * E.card) := by
  classical
  have cmp (h : G) : eligible E U h ⊆ eligible E H h := by
    intro w hw
    obtain ⟨he,hu⟩ := mem_eligible.mp hw
    exact mem_eligible.mpr ⟨he, sub hu⟩
  apply (Nat.mul_le_mul_left (Fintype.card G) (sum_le_sum
    (fun h _ => Nat.pow_le_pow_left (card_le_card (cmp h)) 2))).trans
  have hi :
      (Fintype.card G:ℝ) * (∑ h, ((eligible E H h).card:ℝ)^2) ≤
        (E.card:ℝ)^2 * (H.card:ℝ)^2 + B * (Fintype.card G * (E.card:ℝ)) := by
    rw [← parseval_pairs, ← parseval_set E,
      ← sum_erase_add univ _ (mem_univ (0 : AddChar G ℂ)),
      main_term E,main_term H,add_comm]
    apply add_le_add le_rfl
    rw [mul_sum]
    apply le_trans (b:=∑ χ ∈ univ.erase (0 : AddChar G ℂ), B * ‖spectrum E χ‖^2)
    · apply sum_le_sum
      intro χ hχ
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (flat χ (mem_erase.mp hχ).1) (sq_nonneg _)
    · exact sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  exact_mod_cast hi

open ModularGame.Mixing
variable {I : Type*} {M : Matching I G} {x : I → G}

open scoped Classical in
theorem spectral_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (j : ℕ) {a : ℝ} (ap : 0 ≤ a) :
    forecast x (fun N => if ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
        2 * (bias M.holes.card j + a) ≤ ‖spectrum N.holes χ‖ then 1 else 0) j M ≤
      4 * (Fintype.card G:ℝ) * Real.exp (-(a^2)/(18*M.holes.card)) := by
  let chars := (univ : Finset (AddChar G ℂ)).erase 0
  let r (χ : AddChar G ℂ) (t : G) := (χ t).re
  let i (χ : AddChar G ℂ) (t : G) := (χ t).im
  have zero (χ : AddChar G ℂ) (hχ : χ ∈ chars) : ∑ t, χ t = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr (mem_erase.mp hχ).1
  have zr (χ : AddChar G ℂ) (hχ : χ ∈ chars) : ∑ t, r χ t = 0 := by
    rw [← Complex.re_sum, zero χ hχ,Complex.zero_re]
  have zi (χ : AddChar G ℂ) (hχ : χ ∈ chars) : ∑ t, i χ t = 0 := by
    rw [← Complex.im_sum, zero χ hχ,Complex.zero_im]
  have sr (χ : AddChar G ℂ) (_ : χ ∈ chars) (t : G) : |r χ t| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (χ.norm_apply _).le
  have si (χ : AddChar G ℂ) (_ : χ ∈ chars) (t : G) : |i χ t| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (χ.norm_apply _).le
  have both := add_le_add (flat chars r ok pos zr sr j ap) (flat chars i ok pos zi si j ap)
  rw [← forecast_add] at both
  apply le_trans _ (both.trans ?_)
  · apply forecast_mono
    intro N
    split
    next large =>
      obtain ⟨χ,hχ,hi⟩ := large
      have mem : χ ∈ chars := mem_erase.mpr ⟨hχ,mem_univ _⟩
      have e : ‖spectrum N.holes χ‖ ≤ |score (r χ) N| + |score (i χ) N| := by
        simpa only [spectrum,Complex.re_sum,Complex.im_sum,r,i,score] using
          Complex.norm_le_abs_re_add_abs_im (spectrum N.holes χ)
      split_ifs <;> norm_num
      all_goals
        rename_i nr ni
        push Not at nr ni
        linarith [nr χ mem,ni χ mem]
    next => split_ifs <;> norm_num
  · have size : (chars.card:ℝ) ≤ Fintype.card G := by
      exact_mod_cast (card_le_univ chars).trans (AddChar.card_eq (α:=G)).le
    linarith [mul_le_mul_of_nonneg_right size
      (Real.exp_nonneg (-(a^2)/(18*M.holes.card)))]

end ModularGame.Endpoints
