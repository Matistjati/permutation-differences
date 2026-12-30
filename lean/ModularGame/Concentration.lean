import ModularGame.CosetCost
import ModularGame.PreparedPrefix

/-!
# Realizing the concentrated cases

Keep enough labels from the large restricted list and add temporary
copies drawn within its support. This leaves exactly L holes. The core
is built by blending or by ordinary global uniform pairs, then all
temporary indices are retired.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Retire

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {D : Finset G} {A V : Finset I}
  {B L u w : ℕ}

def exceptionCap (u w : ℕ) := outside u w + reserveCap u w

omit [AddCommGroup G] in
theorem padded_core (size : Fintype.card I = Fintype.card G)
    (start : Stage (Fintype.card G) L u u) (few : (univ.image x).card ≤ u)
    (room : 6*exceptionCap u w ≤ Fintype.card G) (mass : Fintype.card G ≤ V.card + exceptionCap u w) :
    ∃ (A : Finset I) (B : ℕ) (p : Fin B → G),
      A.card = B+L ∧ B ≤ exceptionCap u w ∧ Padded x univ (V.image x) p (Fintype.card G) u ∧
        (original B A)ᶜ.image (augmented x p) ⊆ V.image x := by
  have count : (V.image x).card ≤ u :=
    (card_le_card (image_mono _ (subset_univ V))).trans few
  have dense : 5*Fintype.card G ≤ 6 * ∑ d ∈ V.image x, amount x univ d := by
    have a : V.card ≤ ∑ d ∈ V.image x, amount x univ d := by
      exact (freq_support V x).symm.le.trans (sum_le_sum
        (fun d _ => amount_mono x d (subset_univ V)))
    omega
  obtain ⟨W,sub,sz⟩ :=
    exists_subset_card_eq (min_le_right (Fintype.card G-L) V.card)
  let B := Fintype.card G-L-W.card
  obtain ⟨p,pad⟩ := padding start.np start.mp count dense B
  have le := start.ml.trans start.order_le
  refine ⟨Wᶜ,B,p,?_,?_,pad,?_⟩
  · rw [card_compl,size]
    unfold B
    omega
  · unfold B
    omega
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    cases j with
    | inl i =>
      have mem : i ∈ W := by simpa [original] using hj
      exact mem_image_of_mem x (sub mem)
    | inr i => exact pad.1 i

def Restricted (x : I → G) (V : Finset I) (L u : ℕ) :=
  (V.image x).card ≤ 2*L ∨
    ∃ (a : G) (K : AddSubgroup G), Nat.card K < u ∧ ∀ i ∈ V, x i-a ∈ K

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem Restricted.transfer {J : Type*} {y : J → G} {U : Finset J}
    (h : Restricted x V L u) (sub : U.image y ⊆ V.image x) : Restricted y U L u := by
  rcases h with few | ⟨a,K,size,inside⟩
  · exact Or.inl ((card_le_card sub).trans few)
  refine Or.inr ⟨a,K,size,?_⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := mem_image.mp (sub (mem_image_of_mem y hi))
  rw [← e]
  exact inside j hj

def directCost (n L : ℕ) := Blend.repairCost n (2*L+1) + 5*n*L

def Direct (x : I → G) (A : Finset I) (M : Matching I G) (z : ℕ) :=
  Blend.Repaired x A M z ∨ Matching.Realization x A M z

theorem direct (start : Stage (Fintype.card G) L u u)
    (lt : A.card < Fintype.card G) (h : Restricted x A L u) :
    ∃ M z, Direct x A M z ∧ M.Valid x ∧ M.used = A ∧ z ≤ directCost (Fintype.card G) L := by
  rcases h with few | ⟨a,K,size,inside⟩
  · obtain ⟨M,z,run,ok,eq,work⟩ := Blend.complete_partial x A (Nat.lt_succ_iff.mpr few) lt
    exact ⟨M,z,Or.inl run,ok,eq,work.trans (Nat.le_add_right _ _)⟩
  obtain ⟨M,z,run,ok,eq,work⟩ := Matching.coset_realize lt start.lp
    (start.ml.trans start.order_le) (size.le.trans start.upper) inside
  exact ⟨M,z,Or.inr run,ok,eq,work.trans (Nat.le_add_left _ _)⟩

def DirectSolution (x : I → G) (L u w : ℕ) :=
  ∃ (V A : Finset I) (B : ℕ) (p : Fin B → G),
    A.card = B+L ∧ B ≤ exceptionCap u w ∧ Restricted x V L u ∧
    Padded x univ (V.image x) p (Fintype.card G) u ∧
    (original B A)ᶜ.image (augmented x p) ⊆ V.image x ∧
    ∃ M z a b t c, Direct (augmented x p) (original B A)ᶜ M z ∧ Prefix x p A M ∧
      z ≤ directCost (Fintype.card G) L ∧ Finish x p M a b t c ∧
      (∀ j, x j = a j + b j) ∧ t*L ≤ 2*(Fintype.card G*(3*B+2*u))*w ∧
      c ≤ 2*L*Fintype.card G

theorem direct_solution (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (start : Stage (Fintype.card G) L u u)
    (big : Fintype.card G < 2^w) (wp : 0 < w) (few : (univ.image x).card ≤ u)
    (room : 6*exceptionCap u w ≤ Fintype.card G) (h : Concentrated x univ L u w) :
    DirectSolution x L u w := by
  obtain ⟨V,_,mass,r⟩ := h
  rw [card_univ,size,add_assoc] at mass
  obtain ⟨A,B,p,count,bound,pad,sub⟩ := padded_core size start few room mass
  have small : (original B A)ᶜ.card < Fintype.card G := by
    rw [prefix_size size count]
    exact Nat.sub_lt start.np start.lp
  have restricted : Restricted x V L u := r
  obtain ⟨M,z,run,valid,used,work⟩ := direct start small (restricted.transfer sub)
  have pref : Prefix x p A M := ⟨valid,used⟩
  have holes := (pref.start size count).1
  obtain ⟨a,b,t,c,endgame⟩ := finish size zero big wp start.lp pad valid holes.ge (by omega)
  exact ⟨V,A,B,p,count,bound,r,pad,sub,M,z,a,b,t,c,run,pref,work,endgame⟩

end ModularGame.Few
