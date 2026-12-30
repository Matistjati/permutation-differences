import ModularGame.Reserve.GeneratorBank

/-!
# A population of representatives and a separate pool of last labels

The population survives arbitrary deletions of earlier reserves, including
all choices made in the quotient branch. Drawing an arbitrary subset of
the population preserves injectivity and disjointness.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve

variable {G I : Type*} [DecidableEq G] [DecidableEq I] {U A V Z X : Finset I}
  {x : I → G} {p q d : ℕ}

omit [DecidableEq I] in
theorem distinct_subset (large : d ≤ (U.image x).card) :
    ∃ V ⊆ U, Set.InjOn x ↑V ∧ V.card = d := by
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq large
  have surj : Set.SurjOn x (↑U : Set I) (↑D : Set G) := fun _ h => mem_image.mp (sub h)
  obtain ⟨V,inc,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ surj
  exact ⟨V,inc,inj,by rw [← card_image_iff.mpr inj,eq,sz]⟩

structure Pools (x : I → G) (U A : Finset I) (d p : ℕ) (X Z : Finset I) : Prop where
  starts : X ⊆ U \ A
  last : Z ⊆ U \ A
  apart : Disjoint X Z
  unique : Set.InjOn x ↑(X ∪ Z)
  population : X.card = d
  endSize : Z.card = p

theorem populations (x : I → G) (U A : Finset I) (d p : ℕ)
    (room : d+p+A.card ≤ (U.image x).card) :
    ∃ X Z, Pools x U A d p X Z := by
  have many : d+p ≤ ((U \ A).image x).card := by
    have le : U.image x ⊆ (U \ A).image x ∪ A.image x := by
      intro g hg
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      by_cases h : i ∈ A
      · exact mem_union_right _ (mem_image_of_mem x h)
      exact mem_union_left _ (mem_image_of_mem x (mem_sdiff.mpr ⟨hi,h⟩))
    have cap := (card_le_card le).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    omega
  obtain ⟨V,sub,inj,sz⟩ := distinct_subset many
  obtain ⟨X,inc,cx⟩ := exists_subset_card_eq (show d ≤ V.card by omega)
  refine ⟨X,V \ X,inc.trans sub,sdiff_subset.trans sub,?_,?_,cx,?_⟩
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  · exact inj.mono (show (↑(X ∪ (V \ X)) : Set I) ⊆ ↑V from
      union_subset inc sdiff_subset)
  · rw [card_sdiff_of_subset inc]
    omega

omit [DecidableEq G] in
theorem Pools.sample (a : Pools x U A d p X Z) (incl : V ⊆ X) :
    Pools x U A V.card p V Z :=
  ⟨incl.trans a.starts,a.last,a.apart.mono_left incl,
    a.unique.mono (by exact union_subset_union incl (Subset.refl Z) :
      ↑(V ∪ Z) ⊆ (↑(X ∪ Z) : Set I)),rfl,a.endSize⟩

omit [DecidableEq G] in
theorem Pools.reserve (a : Pools x U A d p X Z) (sub : A ⊆ U) :
    A ∪ X ∪ Z ⊆ U ∧ Disjoint A (X ∪ Z) ∧ (A ∪ X ∪ Z).card = A.card + d + p := by
  have dis : Disjoint A (X ∪ Z) :=
    disjoint_left.mpr fun _ inA h => (mem_sdiff.mp ((union_subset a.starts a.last) h)).2 inA
  refine ⟨union_subset (union_subset sub (a.starts.trans sdiff_subset))
    (a.last.trans sdiff_subset),dis,?_⟩
  rw [union_assoc,card_union_of_disjoint dis,card_union_of_disjoint a.apart,
    a.population,a.endSize,add_assoc]

end ModularGame.Reserve
