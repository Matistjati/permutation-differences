import ModularGame.Reserve.ListBank
import ModularGame.Reserve.Substitution
import ModularGame.Actual

/-!
# Exceptional destinations for the quotient walks

At every stage the number of exceptions is bounded by the current
number of holes plus the original number of outliers. All temporary
copies are in the main coset. The same exceptional set works for all
packets in a trial and for every choice of list prefix.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Flow.Split Long.ListWalk

variable {G H I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [AddCommGroup H] {x : I → G} {Q : Matching I G}
  {σ : Equiv.Perm G} {φ : G →+ H} {c : H} {U V : Finset I} {e : ℕ}

theorem exception_set (ok : Q.Valid x) (ext : Extends Q x σ)
    (sub : Q.used ⊆ U) (loss : U.card ≤ V.card + e) (incl : V ⊆ U)
    (inside : ∀ i ∈ V, φ (x i) = c) :
    ∃ W : Finset G, Q.vacant x ⊆ W ∧ W.card ≤ Q.holes.card + e ∧
      ∀ w ∉ W, φ w = φ (σ.symm w) + c := by
  let B := Q.used ∩ V
  let W := (B.image (Q.dest x))ᶜ
  have slice : B ⊆ Q.used := inter_subset_left
  refine ⟨W,?_,?_,?_⟩
  · exact compl_le_compl (image_mono _ slice)
  · have used := ok.card_used_le
    have le : Q.used.card ≤ B.card + e := by
      have count := card_union_add_card_inter Q.used V
      have cap := card_le_card (union_subset sub incl)
      unfold B
      omega
    unfold W
    rw [card_compl,card_image_of_injOn (ok.right.mono slice),ok.card_holes]
    omega
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show w ∈ B.image (Q.dest x) by simpa [W] using hw)
    obtain ⟨old,mem⟩ := mem_inter.mp hi
    have same : σ.symm (Q.dest x i) = Q.src i := by
      rw [← ext _ old,Equiv.symm_apply_apply]
    rw [same,Matching.dest,map_add,inside _ mem]

variable {y : I → G} {A : Finset I} {T : Finset G} {K : AddSubgroup G} {a : G} {b : ℕ}

omit [DecidableEq G] [Fintype G] [DecidableEq I] in
theorem quotient_eq {g : G} (h : g-a ∈ K) :
    QuotientAddGroup.mk' K g = QuotientAddGroup.mk' K a := by
  rw [← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr h

theorem Substitution.exceptions {M : Matching (I ⊕ I) G}
    (s : Substitution x y A T b) (ok : M.Valid (Sum.elim x y))
    (ext : Extends M (Sum.elim x y) σ) (sub : M.used ⊆ U.disjSum A)
    (loss : U.card ≤ V.card + e) (incl : V ⊆ U)
    (inside : ∀ i ∈ V, x i-a ∈ K) (targets : ∀ g ∈ T, g-a ∈ K) :
    let ψ := QuotientAddGroup.mk' K
    ∃ W : Finset G, M.vacant (Sum.elim x y) ⊆ W ∧ W.card ≤ M.holes.card + e ∧
      ∀ w ∉ W, ψ w = ψ (σ.symm w) + ψ a := by
  dsimp only
  apply exception_set (V := V.disjSum A) ok ext sub
  · rw [card_disjSum,card_disjSum]
    omega
  · rintro (i|i) hi
    · exact inl_mem_disjSum.mpr (incl (inl_mem_disjSum.mp hi))
    · exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · exact quotient_eq (inside i (inl_mem_disjSum.mp hi))
    · exact quotient_eq (targets _ (s.chosen i (inr_mem_disjSum.mp hi)))

end ModularGame.Reserve
