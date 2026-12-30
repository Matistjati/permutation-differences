import ModularGame.Support.Spectrum
import ModularGame.WalkSetting

/-!
# A fixed exceptional set for every large unused subpool
-/
open Finset
noncomputable section
namespace ModularGame.Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  {x : I → G} {Z T U : Finset I} {F : ℕ}

theorem outside_card (cap : ∀ a, freq Z x a ≤ F) :
    (outside x Z).card * Z.card ≤ 256 * Fintype.card G * F := by
  classical
  by_cases zero : Z.card = 0
  · simp [zero]
  have line (χ : AddChar G ℂ) (hχ : χ ∈ outside x Z) :
      ((Z.card:ℝ)/16)^2 ≤ ‖∑ i ∈ Z, χ (x i)‖^2 :=
    pow_le_pow_left₀ (by positivity) (mem_filter.mp hχ).2.le _
  have bound := (sum_le_sum line).trans (sum_le_univ_sum_of_nonneg fun χ =>
    sq_nonneg ‖∑ i ∈ Z, χ (x i)‖)
  rw [sum_const,nsmul_eq_mul,Endpoints.parseval] at bound
  have sq : (∑ a, (freq Z x a:ℝ)^2) ≤ (F:ℝ) * Z.card := by
    have mass : (∑ a, freq Z x a) = Z.card := by
      rw [show (∑ a, freq Z x a) = _ from sum_card_fiberwise_eq_card_filter Z univ x]
      simp
    rw [← mass,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun a _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap a)) (Nat.cast_nonneg _)
  have total : ((outside x Z).card:ℝ) * Z.card ≤ 256 * Fintype.card G * F := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Z.card by positivity)
    unfold freq at sq
    linarith only [bound,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (Fintype.card G))]
  exact_mod_cast total

theorem transform_eq (x : I → G) (U : Finset I) (χ : AddChar G ℂ) :
    Smooth.transform (Samples.law (Samples.values x U)) χ =
      (∑ i ∈ U, χ (x i)) / (U.card:ℂ) := by
  simp only [Smooth.transform,Samples.law,Samples.avg,Complex.ofReal_div,Complex.ofReal_sum,
    Fintype.card_coe,Complex.ofReal_natCast,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  have line (i : ↥U) (_ : i ∈ univ) :
      ∑ a, (Samples.hit (Samples.values x U i) a:ℂ)*χ a = χ (x i.val) := by
    rw [sum_eq_single (Samples.values x U i)]
    · simp [Samples.hit,Samples.values]
    · intro a _ ne
      simp [Samples.hit,Ne.symm ne]
    simp
  rw [sum_congr rfl line,sum_coe_sort U (fun i => χ (x i))]

variable [DecidableEq I]

theorem Good.robust (good : Good x Z T) (sub : U ⊆ T) (large : 9*T.card ≤ 10*U.card) :
    Smooth.Exceptions (Samples.law (Samples.values x U)) (outside x Z) := by
  intro χ regular
  rw [transform_eq,norm_div,Complex.norm_natCast]
  by_cases zero : U.card = 0
  · rw [zero,Nat.cast_zero,div_zero]
    norm_num
  have lost : ‖∑ i ∈ T \ U, χ (x i)‖ ≤ ((T \ U).card:ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [χ.norm_apply]
  have bound : ‖∑ i ∈ U, χ (x i)‖ ≤ ‖∑ i ∈ T, χ (x i)‖ + ‖∑ i ∈ T \ U, χ (x i)‖ := by
    have eq : ∑ i ∈ U, χ (x i) = (∑ i ∈ T, χ (x i)) - ∑ i ∈ T \ U, χ (x i) := by
      rw [← sum_sdiff sub,add_sub_cancel_left]
    rw [eq]
    exact norm_sub_le _ _
  have size : 9*(T.card:ℝ) ≤ 10*U.card := by exact_mod_cast large
  have card : ((T \ U).card:ℝ) + U.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  rw [div_le_iff₀ (by positivity)]
  linarith only [bound,lost,size,card,good χ regular]

theorem Good.conditions {m w A Q K : ℕ} (good : Good x Z T) (sub : U ⊆ T)
    (large : 9*T.card ≤ 10*U.card) (cap : ∀ a, freq Z x a ≤ F)
    (many : Q*F ≤ K*Z.card) (pop : 0 < Z.card)
    (range : Samples.Scale.Range (Fintype.card G) m U.card w A Q) :
    Samples.Conditions x U m w Q (Samples.Scale.time w) (Samples.Scale.moment (256*K) w)
      (Samples.Scale.load A w Q) (Samples.Scale.ratio A w) := by
  apply range.conditions (good.robust sub large)
  apply Nat.le_of_mul_le_mul_right _ pop
  linarith only [Nat.mul_le_mul_left Q (outside_card cap),
    Nat.mul_le_mul_left (256*Fintype.card G) many]

end ModularGame.Support
