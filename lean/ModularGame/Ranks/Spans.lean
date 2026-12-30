import ModularGame.Ranks.Position
import ModularGame.Ranks.Blocks
import ModularGame.Parts

/-!
# Disjoint spans of a subset with a bounded scan per span
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution ModularGame.Dense

variable {G : Type*} [AddCommGroup G] [Fintype G] {h c B : ℕ}
  (L : Ladder G h c) (S : Finset G)

def span (j : Fin B) : Finset G := univ.filter (fun x =>
  start S.card B j.val ≤ place L S x ∧ place L S x < start S.card B (j.val+1))

theorem span_segment (j : Fin B) :
    ∃ a b, (↑(span L S j) : Set G) = interval L a b := by
  obtain ⟨a,_,low⟩ := place_cut L S (start S.card B j.val)
  obtain ⟨b,_,high⟩ := place_cut L S (start S.card B (j.val+1))
  refine ⟨a,b,?_⟩
  ext x
  simp only [span,mem_coe,mem_filter,mem_univ,true_and,interval,Set.mem_ofPred_eq,low]
  rw [← not_le,high,not_le]

theorem span_disjoint (bp : 0 < B) :
    (↑(univ : Finset (Fin B)) : Set (Fin B)).PairwiseDisjoint (span L S) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨lx,ux⟩ := (mem_filter.mp hx).2
  obtain ⟨ly,uy⟩ := (mem_filter.mp hy).2
  let t : Fin S.card := ⟨_,ux.trans_le (start_end bp i)⟩
  have one := (contains bp t i.val).mp ⟨lx,ux⟩
  have two := (contains bp t j.val).mp ⟨ly,uy⟩
  exact ne (Fin.ext (one.symm.trans two))

theorem span_cover (bp : 0 < B) :
    ∀ x ∈ S, ∃ j ∈ (univ : Finset (Fin B)), x ∈ span L S j := by
  intro x hx
  obtain ⟨j,inside,_⟩ := block_unique bp ⟨_,place_lt L hx⟩
  exact ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,inside⟩⟩

theorem span_reflect [DecidableEq G] {q : ℕ} (size : Fintype.card G ≤ 2^q) (j : Fin B) (w : G) :
    Pieces L (↑(Dense.reflected w (span L S j)) : Set G) (12*q+1) := by
  obtain ⟨a,b,e⟩ := span_segment L S j
  rw [Dense.reflected,coe_image,e]
  exact reflected_log L size w a b

variable [DecidableEq G]

theorem width_small {p : ℕ} (bp : 0 < B) (bd : B ≤ p) (j : ℕ) :
    width p B j ≤ p ⌈/⌉ B := by
  have bound : p ≤ (p ⌈/⌉ B)*B := by
    rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul bp).mp le_rfl
  by_contra! h
  have := Nat.mul_le_mul_right B h
  rw [Nat.succ_mul] at this
  have := (width_bounds bp bd j).2
  omega

theorem scan (bp : 0 < B) (bd : B ≤ S.card) (j : Fin B) :
    (S ∩ span L S j).card ≤ S.card ⌈/⌉ B := by
  let U := S ∩ span L S j
  have inside : U ⊆ S := inter_subset_left
  have sub : U.image (place L S) ⊆ Ico (start S.card B j.val) (start S.card B (j.val+1)) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_Ico.mpr (mem_filter.mp (mem_inter.mp hx).2).2
  have count := card_le_card sub
  rw [card_image_of_injOn ((place_inj L S).mono inside),Nat.card_Ico] at count
  exact count.trans (width_small bp bd j.val)

theorem query (bp : 0 < B) (bd : B ≤ S.card) {T : Finset G} {w : G}
    (enough : 2*T.card < multiplicity S w) :
    ∃ j : Fin B, let A := span L S j
      forbidden T w A < (localPairs S w A).card ∧ (S ∩ A).card ≤ S.card ⌈/⌉ B ∧
      ∃ p ∈ localPairs S w A, p.1 ∉ T ∧ p.2 ∉ T := by
  obtain ⟨j,_,test,hit⟩ := part_query (span_disjoint L S bp) (span_cover L S bp) enough
  exact ⟨j,test,scan L S bp bd j,hit⟩

end ModularGame.Ranks
