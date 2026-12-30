import ModularGame.Closing
import Mathlib.Logic.Equiv.Fintype

/-!
# Counting the fresh labels and transferring a matching

The unchanged slots are exactly those old destinations off the
patches. The remaining labels admit an injection into the prescribed
reserve by a separate finite matching within each label class.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {J I G : Type*} [DecidableEq G] [AddCommGroup G]
  {D T A : Finset G} {σ : Equiv.Perm G} {h : G} {W : Finset J}
  {w : J → Journey T σ} {t u y : J → G} {C : ℕ}

theorem Family.gain [Fintype G] [DecidableEq J] (family : Family A D W w t u y h C) :
    ∃ (N : Matching (G ⊕ J) G) (z : G ⊕ J → G) (K : Finset G),
      N.Valid z ∧ N.used.card = A.card + W.card ∧ K ⊆ A ∧
      (∀ q ∈ K, Sum.inl q ∈ N.used ∧ z (.inl q) = q - σ.symm q) ∧
      (∀ j ∈ N.used \ K.image Sum.inl, z j ∈ D) ∧
      (N.used \ K.image Sum.inl).card ≤ W.card * (4*C+1) := by
  obtain ⟨p,run⟩ := family.apply
  obtain ⟨N,_,_,ok,slots,count,_⟩ := family.close run
  let K := A \ touched W p
  have keep (q : G) (hq : q ∈ K) :
      Sum.inl q ∈ N.used ∧ labels σ W p y (.inl q) = q - σ.symm q := by
    obtain ⟨old,off⟩ := mem_sdiff.mp hq
    refine ⟨?_,?_⟩
    · rw [slots]
      exact mem_union_left _ (mem_image_of_mem _ (mem_union_right _ old))
    · change q - patched σ W p q = _
      rw [off_patch off]
  refine ⟨N,_,K,ok,count,sdiff_subset,keep,?_,?_⟩
  · intro j hj
    obtain ⟨mem,new⟩ := mem_sdiff.mp hj
    rw [slots] at mem
    rcases mem_union.mp mem with left | right
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp left
      apply family.placed run
      rcases mem_union.mp hq with touch | old
      · exact touch
      · by_contra off
        exact new (mem_image_of_mem _ (mem_sdiff.mpr ⟨old,off⟩))
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp right
      exact family.last _ (mem_filter.mp hi).1
  · have sub : K.image (Sum.inl : G → G ⊕ J) ⊆ N.used := by
      intro j hj
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      exact (keep _ hq).1
    rw [card_sdiff_of_subset sub,card_image_of_injective _ Sum.inl_injective,count,
      Nat.mul_add,Nat.mul_one]
    have le : A.card ≤ K.card + (touched W p).card := card_le_card_sdiff_add_card
    have size := family.size run
    omega

omit [AddCommGroup G] in
theorem reserve_map [Nonempty I] {U : Finset J} {S : Finset I} {x : I → G} {z : J → G}
    (mem : ∀ j ∈ U, z j ∈ D)
    (room : ∀ d ∈ D, U.card ≤ (S.filter (fun i => x i = d)).card) :
    ∃ f : J → I, Set.InjOn f (↑U : Set J) ∧
      ∀ j ∈ U, f j ∈ S ∧ x (f j) = z j := by
  classical
  let L (d : G) := U.filter (fun j => z j = d)
  let R (d : G) := S.filter (fun i => x i = d)
  have size (d : G) : Fintype.card ↥(L d) ≤ Fintype.card ↥(R d) := by
    rw [Fintype.card_coe,Fintype.card_coe]
    by_cases h : d ∈ D
    · exact (card_filter_le _ _).trans (room d h)
    · have empty : L d = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨a,b⟩ := mem_filter.mp hj
        exact h (b ▸ mem j a)
      simp [empty]
  let e (d : G) := (Function.Embedding.nonempty_of_card_le (size d)).some
  let f (j : J) : I :=
    if hj : j ∈ U then (e (z j) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩).val else Classical.arbitrary I
  have point (d : G) (j : J) (hj : j ∈ U) (same : z j = d) :
      (e d ⟨j,mem_filter.mpr ⟨hj,same⟩⟩).val = f j := by
    subst d
    simp [f,hj]
  have ok (j : J) (hj : j ∈ U) : f j ∈ S ∧ x (f j) = z j := by
    rw [← point _ _ hj rfl]
    exact mem_filter.mp (e (z j) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩).property
  refine ⟨f,?_,ok⟩
  intro i hi j hj eq
  have same := (ok i hi).2.symm.trans ((congrArg x eq).trans (ok j hj).2)
  have h := (point _ _ hi same).trans (eq.trans (point _ _ hj rfl).symm)
  exact congrArg Subtype.val ((e (z j)).injective (Subtype.ext h))

omit [DecidableEq G] in
theorem transfer [DecidableEq I] [Nonempty J] {N : Matching J G} {x : I → G} {z : J → G}
    (ok : N.Valid z) {f : J → I} (inj : Set.InjOn f (↑N.used : Set J))
    (eq : ∀ j ∈ N.used, x (f j) = z j) :
    ∃ Q : Matching I G, Q.Valid x ∧ Q.used = N.used.image f ∧
      ∀ j ∈ N.used, Q.src (f j) = N.src j := by
  let s (i : I) := N.src (Function.invFunOn f (↑N.used : Set J) i)
  let Q : Matching I G := ⟨N.used.image f,s⟩
  have e (j : J) (hj : j ∈ N.used) : Q.src (f j) = N.src j :=
    congrArg N.src (inj.leftInvOn_invFunOn hj)
  have d (j : J) (hj : j ∈ N.used) : Q.dest x (f j) = N.dest z j := by
    unfold Matching.dest
    rw [e j hj,eq j hj]
  refine ⟨Q,⟨?_,?_⟩,rfl,e⟩
  · intro i hi j hj same
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    rw [e a ha,e b hb] at same
    exact congrArg f (ok.left ha hb same)
  · intro i hi j hj same
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    rw [d a ha,d b hb] at same
    exact congrArg f (ok.right ha hb same)

end ModularGame.Flow.Split
