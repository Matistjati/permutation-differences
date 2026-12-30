import ModularGame.Long.SampleTail
import ModularGame.Long.Tables
import ModularGame.Hierarchy.Degree

/-!
# One sample protects all later first-label subpools
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long
open Support Samples

variable {G I J : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {x : I → G} {Z T : Finset I} {d d' w p : ℕ}

def Robust (x : I → G) (T : Finset I) (d : ℕ) :=
  ∀ U ⊆ T, 9*T.card ≤ 10*U.card → GoodPool x U d

omit [DecidableEq I] in
theorem GoodPool.lower (good : GoodPool x T d) (le : d' ≤ d) : GoodPool x T d' := by
  obtain ⟨E,exc,size⟩ := good
  exact ⟨E,exc,(Nat.mul_le_mul_right _ le).trans size⟩

omit [DecidableEq I] in
theorem Robust.lower (rob : Robust x T d) (le : d' ≤ d) : Robust x T d' :=
  fun U sub large => (rob U sub large).lower le

omit [DecidableEq I] in
theorem Robust.image [DecidableEq J] {y : J → G} {f : I → J} (rob : Robust x T d)
    (inj : Function.Injective f) (eq : ∀ i, y (f i) = x i) : Robust y (T.image f) d := by
  intro U sub large
  obtain ⟨V,inside,rfl⟩ := subset_image_iff.mp sub
  rw [card_image_of_injective _ inj,card_image_of_injective _ inj] at large
  obtain ⟨E,exc,size⟩ := rob V inside large
  refine ⟨E,?_,size⟩
  intro χ regular
  have est := exc χ regular
  rw [transform_eq] at est ⊢
  rw [sum_image inj.injOn,card_image_of_injective _ inj]
  simpa only [eq] using est

theorem Robust.inl [DecidableEq J] (rob : Robust x T d) (y : J → G) :
    Robust (Sum.elim x y) (T.image Sum.inl) d :=
  rob.image Sum.inl_injective (fun _ => rfl)

theorem robust_of_good (inj : Set.InjOn x ↑Z) (few : d ≤ Z.card) (good : Good x Z T) :
    Robust x T d := by
  intro U sub large
  refine ⟨outside x Z,good.robust sub large,?_⟩
  have bound := outside_card (Hierarchy.injective_iff.mp inj)
  rw [mul_one,mul_comm (outside x Z).card] at bound
  exact (Nat.mul_le_mul_right _ few).trans bound

theorem sample_error (small : 16*p ≤ Z.card) (inj : Set.InjOn x ↑Z) (few : d ≤ Z.card) :
    (samplePool Z p small).next (fun T => flag (¬ Robust x T d)) ≤
      4*Fintype.card G*Real.exp (-p/4096) := by
  let C := (outside x Z)ᶜ
  let val (χ : AddChar G ℂ) (T : Finset I) := flag ((p:ℝ)/2 < ‖∑ i ∈ T, χ (x i)‖)
  have line (T : Finset I) (h : T ⊆ Z ∧ T.card = p) :
      flag (¬ Robust x T d) ≤ ∑ χ ∈ C, val χ T := by
    have nn (χ : AddChar G ℂ) (_ : χ ∈ C) : 0 ≤ val χ T := flag_nn _
    by_cases ok : Robust x T d
    · simpa only [flag_not (not_not.mpr ok)] using sum_nonneg nn
    have bad : ¬ Good x Z T := fun good => ok (robust_of_good inj few good)
    unfold Good at bad
    push Not at bad
    obtain ⟨χ,out,large⟩ := bad
    rw [h.2] at large
    apply le_trans _ (single_le_sum nn (mem_compl.mpr out))
    unfold val
    rw [flag_of ok,flag_of large]
  apply ((samplePool Z p small).moment.mono line).trans
  rw [Spin.sum]
  apply (sum_le_sum (s:=C) fun χ hχ => sample_char small (mem_compl.mp hχ)).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (C.card:ℝ)]
  have le : C.card ≤ Fintype.card G := by
    apply (card_le_univ C).trans
    rw [AddChar.card_eq]
  gcongr

theorem sample_failure (small : 16*p ≤ Z.card) (inj : Set.InjOn x ↑Z) (few : d ≤ Z.card)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) (large : 32768*w ≤ p) :
    (samplePool Z p small).next (fun T => flag (¬ Robust x T d)) ≤ 1/16 :=
  (sample_error small inj few).trans (error_bound big lo large)

end ModularGame.Long
