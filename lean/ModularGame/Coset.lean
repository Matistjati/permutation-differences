import ModularGame.Random
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Reflection confines a path to two cosets

A single global uniform-pair process suffices for the coset case.
The step has both the usual pair bound and an absolute bound by twice
the subgroup order, even when the two holes lie in different cosets.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {G I : Type*} [AddCommGroup G] {K : AddSubgroup G}
  {a h s v : G} {x : I → G} {M : Matching I G} {m : ℕ}

theorem Walk.cosets (d : ∀ i ∈ M.used, x i-a ∈ K) (walk : M.Walk x h s v m) :
    v-s ∈ K ∨ v-(h-a-s) ∈ K := by
  induction walk with
  | stop => exact Or.inl (by simp)
  | @step i hi _ _ ih =>
    rcases ih with left | right
    · right
      rw [show M.src i - (h-a-s) = -((M.head x h i-s) + (x i-a)) by
        unfold head dest; abel]
      exact K.neg_mem (K.add_mem left (d i hi))
    · left
      rw [show M.src i - s = -((M.head x h i-(h-a-s)) + (x i-a)) by
        unfold head dest; abel]
      exact K.neg_mem (K.add_mem right (d i hi))

variable [Fintype G]

theorem path_cosets (ok : M.Valid x) (d : ∀ i ∈ M.used, x i-a ∈ K) (h s : G) :
    (M.path x h s).card ≤ 2*Nat.card K := by
  classical
  let U (v : G) := (univ : Finset K).image (fun k : ↥K => (k:G)+v)
  have size (v : G) : (U v).card ≤ Nat.card K := by
    exact card_image_le.trans (by rw [card_univ,Nat.card_eq_fintype_card])
  have mem {y v : G} (hy : y-v ∈ K) : y ∈ U v :=
    mem_image.mpr ⟨⟨y-v,hy⟩,mem_univ _,sub_add_cancel _ _⟩
  have sub : (M.path x h s).image M.src ⊆ U s ∪ U (h-a-s) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨_,walk⟩ := (mem_path.mp hi).2
    exact mem_union.mpr ((walk.cosets d).imp mem mem)
  rw [← card_image_iff.mpr (ok.left.mono (by exact path_subset :
    ↑(M.path x h s) ⊆ (↑M.used : Set I))), two_mul]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (size _) (size _)))

end ModularGame.Matching
