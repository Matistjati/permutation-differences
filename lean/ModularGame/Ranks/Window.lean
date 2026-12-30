import ModularGame.Ranks.Local
import ModularGame.DenseWindows

/-!
# Windows from a common partition of the group order

This is the input to Dense.realize, now with both subsets inside
specific cells of the same chain, at the same level. The extra one
in the budget for a Plan accounts for division with remainder.
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution ModularGame.Dense
universe v

variable {G H : Type v} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  {I : Type} [Fintype I] {h c u : ℕ} {L : Ladder G h c}
  {p m : ℕ} {J : Type*}

theorem Plan.select (P : Plan L 1 u I H) (Y : Finset J) (x : J → G)
    (enough : u*p ≤ Y.card) :
    ∃ C ⊆ Y, C.card = p ∧ ∃ i, ∀ j ∈ C, x j ∈ P.part i := by
  classical
  choose i inside using fun j => (P.cover (x j)).exists
  obtain ⟨t,_⟩ := (P.cover 0).exists
  have maps : ∀ j ∈ Y, i j ∈ (univ : Finset I) := fun _ _ => mem_univ _
  have bound : (univ : Finset I).card • p ≤ Y.card := by
    rw [smul_eq_mul,card_univ]
    exact (Nat.mul_le_mul_right _ P.few).trans enough
  obtain ⟨s,_,hs⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps ⟨t,mem_univ t⟩ bound
  obtain ⟨C,sub,sz⟩ := exists_subset_card_eq hs
  refine ⟨C,sub.trans (filter_subset _ _),sz,s,?_⟩
  intro j hj
  rw [← (mem_filter.mp (sub hj)).2]
  exact inside j

variable [DecidableEq G] {S : Finset G} {C : Finset J} {x : J → G}

theorem Plan.support (P : Plan L 1 u I H) {i j : I}
    (ins : ∀ s ∈ S, s ∈ P.part i) (inc : ∀ z ∈ C, x z ∈ P.part j) :
    (u+1) * (sums S).card ≤ 8*Fintype.card G ∧
    (u+1) * (targets S C x).card ≤ 12*Fintype.card G := by
  let W := Set.image2 (·+·) (P.part i) (P.part i)
  have sw : (↑(sums S) : Set G) ⊆ W := by
    intro w hw
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
    exact ⟨a,ins a ha,b,ins b hb,rfl⟩
  have tw : (↑(targets S C x) : Set G) ⊆ Set.image2 (·+·) W (P.part j) := by
    intro w hw
    obtain ⟨⟨z,t⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hz,ht⟩ := mem_product.mp hp
    exact ⟨t,sw (mem_filter.mp ht).1,x z,inc z hz,add_comm _ _⟩
  rw [← Set.ncard_coe_finset,← Set.ncard_coe_finset]
  exact ⟨(Nat.mul_le_mul_left _ (Set.ncard_le_ncard sw)).trans (P.pair_budget i i).1,
    (Nat.mul_le_mul_left _ (Set.ncard_le_ncard tw)).trans (P.triple_budget i i j).1⟩

theorem dense_windows (L : Ladder G h c) (x : J → G) {l : ℕ} (lp : 0 < l) :
    Windows x l := by
  intro F Y count _
  have bound := card_le_univ F
  have pp : 0 < l^2 := by positivity
  rcases le_or_gt (l^2) Y.card with large|tail
  · have positive := (Nat.one_le_div_iff pp).mpr large
    have small : Y.card/(l^2) ≤ Fintype.card G :=
      (Nat.div_le_self _ _).trans (by omega)
    obtain ⟨I,_,H,_,_,⟨P⟩⟩ := partition L positive small
    have ub := Nat.div_mul_le_self Y.card (l^2)
    obtain ⟨S,sub,sz,i,ins⟩ := P.select F id (p:=l^2) (by omega)
    obtain ⟨C,sub',sz',j,inc⟩ := P.select Y x ub
    obtain ⟨cs,ct⟩ := P.support ins inc
    have total {t : ℕ} (cap : (Y.card/(l^2)+1)*t ≤ 12*Fintype.card G) :
        Y.card*t ≤ 12*Fintype.card G*l^2 := by
      calc
        _ ≤ (l^2*(Y.card/(l^2)+1))*t :=
          Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ pp).le
        _ = ((Y.card/(l^2)+1)*t)*l^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ cap
    rw [max_eq_left large,min_eq_right large]
    exact ⟨S,sub,C,sub',sz,sz',total (by omega),total ct⟩
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show l^2 ≤ F.card by omega)
  rw [min_eq_left tail.le,max_eq_right tail.le]
  have total (U : Finset G) : l^2*U.card ≤ 12*Fintype.card G*l^2 := by
    have := card_le_univ U
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨S,sub,Y,Subset.rfl,sz,rfl,total _,total _⟩

end ModularGame.Ranks
