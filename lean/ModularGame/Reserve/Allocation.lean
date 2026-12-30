import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union

/-!
# Reserving disjoint blocks of occurrences

Each task has a prescribed upper bound on the number of occurrences
it can consume. If the greedy procedure cannot continue, the failure
certificate records the remaining pool and the size of the loss.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve

variable {I J : Type*} [DecidableEq I] {U A : Finset I} {T : Finset J}
  {price : J → ℕ} {valid : J → Finset I → Prop} {B : J → Finset I}

structure Allocation (U : Finset I) (T : Finset J) (price : J → ℕ)
    (valid : J → Finset I → Prop) (A : Finset I) (B : J → Finset I) : Prop where
  subset : A ⊆ U
  cap : A.card ≤ ∑ t ∈ T, price t
  part : ∀ t ∈ T, B t ⊆ A ∧ (B t).card ≤ price t ∧ valid t (B t)
  apart : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → Disjoint (B t) (B s)

variable [DecidableEq J]

theorem Allocation.extend {t : J} {P : Finset I}
    (prev : Allocation U T price valid A B) (new : t ∉ T)
    (sub : P ⊆ U \ A) (cost : P.card ≤ price t) (good : valid t P) :
    Allocation U (insert t T) price valid (P ∪ A) (Function.update B t P) := by
  refine ⟨union_subset (sub.trans sdiff_subset) prev.subset,?_,?_,?_⟩
  · rw [sum_insert new]
    exact (card_union_le _ _).trans (Nat.add_le_add cost prev.cap)
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact ⟨subset_union_left,cost,good⟩
    · rw [Function.update_of_ne (show j ≠ t by rintro rfl; contradiction)]
      exact ⟨(prev.part j hj).1.trans subset_union_right,(prev.part j hj).2⟩
  · have dis (i : J) (hi : i ∈ T) : Disjoint P (B i) :=
      disjoint_left.mpr fun _ hp hb => (mem_sdiff.mp (sub hp)).2 ((prev.part _ hi).1 hb)
    intro i hi' j hj' ne
    rcases mem_insert.mp hi' with rfl|hi
    · rw [Function.update_self,Function.update_of_ne ne.symm]
      exact dis _ ((mem_insert.mp hj').resolve_left ne.symm)
    have ni : i ≠ t := by rintro rfl; contradiction
    rw [Function.update_of_ne ni]
    rcases mem_insert.mp hj' with rfl|hj
    · rw [Function.update_self]
      exact (dis _ hi).symm
    rw [Function.update_of_ne (show j ≠ t by rintro rfl; contradiction)]
    exact prev.apart _ hi _ hj ne

theorem allocate (U : Finset I) (T : Finset J) (price : J → ℕ)
    (valid : J → Finset I → Prop) :
    (∃ A B, Allocation U T price valid A B) ∨
    ∃ t ∈ T, ∃ V ⊆ U, U.card ≤ V.card + ∑ s ∈ T, price s ∧
      ∀ P ⊆ V, P.card ≤ price t → ¬ valid t P := by
  classical
  induction T using Finset.induction_on with
  | empty => exact .inl ⟨∅,fun _ => ∅,by constructor <;> simp⟩
  | @insert t T ht ih =>
    rcases ih with ⟨A,B,a⟩ | ⟨s,hs,V,sub,loss,none⟩
    · by_cases possible : ∃ P ⊆ U \ A, P.card ≤ price t ∧ valid t P
      · obtain ⟨P,sub,cost,good⟩ := possible
        exact .inl ⟨_,_,a.extend ht sub cost good⟩
      refine .inr ⟨t,mem_insert_self _ _,U \ A,sdiff_subset,?_,?_⟩
      · rw [sum_insert ht]
        have eq := card_sdiff_add_card_eq_card a.subset
        have cap := a.cap
        omega
      · intro P sub cost good
        exact possible ⟨P,sub,cost,good⟩
    · refine .inr ⟨s,mem_insert_of_mem hs,V,sub,?_,none⟩
      rw [sum_insert ht]
      omega

end ModularGame.Reserve
