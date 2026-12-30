import ModularGame.FewRun

/-!
# Gathering disjoint lists of generators

At each attempt we either obtain a short list whose differences
generate a subgroup of order at least u, or the remaining labels
are concentrated in a coset of a smaller subgroup. The successful
lists tolerate an arbitrary deletion of up to T occurrences.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Flow

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D F : Finset G} {x : I → G} {U A B : Finset I} {w u : ℕ}

omit [DecidableEq I] in
theorem short_list (big : Fintype.card G < 2^w) (U : Finset I) (x : I → G) :
    ∃ P ⊆ U, P.card ≤ 2*w ∧ reach (P.image x) = reach (U.image x) := by
  obtain ⟨D,sub,sz,span⟩ := small_span (U.image x) big
  have surj : Set.SurjOn x (↑U : Set I) (↑D : Set G) := by
    intro d hd
    exact mem_image.mp (sub hd)
  obtain ⟨P,inside,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ surj
  refine ⟨P,inside,?_,by rwa [eq]⟩
  rw [← card_image_iff.mpr inj,eq]
  exact sz

theorem gather (big : Fintype.card G < 2^w) (x : I → G) (U : Finset I) (u k : ℕ) :
    (∃ V ⊆ U, U.card ≤ V.card + 2*w*k ∧ (reach (V.image x)).card < u) ∨
    (∃ E ⊆ U, E.card ≤ 2*w*k ∧
      ∀ C : Finset I, C.card < k → u ≤ (reach ((E \ C).image x)).card) := by
  induction k generalizing U with
  | zero =>
    exact Or.inr ⟨∅,empty_subset _,by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    by_cases small : (reach (U.image x)).card < u
    · exact Or.inl ⟨U,Subset.rfl,Nat.le_add_right _ _,small⟩
    obtain ⟨P,sub,sz,span⟩ := short_list big U x
    rcases ih (U \ P) with ⟨V,inside,le,miss⟩ | ⟨E,inside,le,robust⟩
    · refine Or.inl ⟨V,inside.trans sdiff_subset,?_,miss⟩
      have count := card_sdiff_add_card_eq_card sub
      rw [Nat.mul_succ]
      omega
    · refine Or.inr ⟨E ∪ P,union_subset (inside.trans sdiff_subset) sub,?_,?_⟩
      · rw [Nat.mul_succ]
        exact (card_union_le _ _).trans (Nat.add_le_add le sz)
      intro C count
      by_cases dis : Disjoint C P
      · have kept : P ⊆ (E ∪ P) \ C :=
          fun _ hp => mem_sdiff.mpr ⟨mem_union_right _ hp,
            fun hc => disjoint_left.mp dis hc hp⟩
        rw [← span] at small
        exact (le_of_not_gt small).trans (card_le_card (reach_mono (image_mono x kept)))
      · obtain ⟨v,hc,hp⟩ := not_disjoint_iff.mp dis
        have less : (C.erase v).card < k := by
          have vp := card_pos.mpr ⟨v,hc⟩
          rw [card_erase_of_mem hc]
          omega
        have kept : E \ C.erase v ⊆ (E ∪ P) \ C := by
          intro i hi
          obtain ⟨mem,clear⟩ := mem_sdiff.mp hi
          have ne : i ≠ v := fun eq => (mem_sdiff.mp (inside mem)).2 (eq.symm ▸ hp)
          exact mem_sdiff.mpr ⟨mem_union_left _ mem,fun hit => clear (mem_erase.mpr ⟨ne,hit⟩)⟩
        exact (robust _ less).trans (card_le_card (reach_mono (image_mono x kept)))

theorem robust_or_small (big : Fintype.card G < 2^w) (x : I → G) (U : Finset I)
    (u T : ℕ) :
    (∃ V ⊆ U, U.card ≤ V.card + 2*w*(T+1) ∧ (reach (V.image x)).card < u) ∨
    (∃ E ⊆ U, E.card ≤ 2*w*(T+1) ∧ Robust x E u T) := by
  rcases gather big x U u (T+1) with small | ⟨E,sub,le,stable⟩
  · exact Or.inl small
  · exact Or.inr ⟨E,sub,le,fun C _ sz => stable C (Nat.lt_succ_iff.mpr sz)⟩

omit [DecidableEq I] in
theorem coset (small : (reach (U.image x)).card < u) :
    ∃ (a : G) (K : AddSubgroup G), Nat.card K < u ∧ ∀ i ∈ U, x i-a ∈ K := by
  classical
  let R := reach (U.image x)
  let K : AddSubgroup G :=
    { carrier := ↑R
      zero_mem' := reach_zero _
      add_mem' := fun hv hw => reach_add hv hw
      neg_mem' := fun {v} hv => by
        change -v ∈ reach (U.image x)
        rw [← zero_sub v]
        exact reach_sub (reach_zero _) hv }
  have card : Nat.card K = R.card := by
    change Nat.card ↥R = R.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  by_cases ne : U.Nonempty
  · obtain ⟨j,hj⟩ := ne
    refine ⟨x j,K,card.trans_lt small,?_⟩
    intro i hi
    exact mem_reach.mpr ⟨1,Ball.single (mem_image_of_mem x hi) (mem_image_of_mem x hj)⟩
  · exact ⟨0,K,card.trans_lt small,fun i hi => (ne ⟨i,hi⟩).elim⟩

end ModularGame.Few
