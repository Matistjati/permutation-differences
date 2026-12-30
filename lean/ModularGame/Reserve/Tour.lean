import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.QuotientGroup
/-!
# Directed walks covering finite abelian groups

We prove the elementary path construction of Holsztyński and Nathanson
(Theorem 3.1 of Holsztyński and Strube). A new generator connects
translated copies of the old path in successive quotient classes.
-/

open Finset
noncomputable section
namespace ModularGame.Reserve

variable {G : Type*} [AddCommGroup G] {K : AddSubgroup G} {D : Finset G}
  {p : ℕ → G} {g : G}

def inverse (K : AddSubgroup G) (H : AddSubgroup (G ⧸ K)) :=
  H.comap (QuotientAddGroup.mk' K)

theorem inverse_card (K : AddSubgroup G) (H : AddSubgroup (G ⧸ K)) :
    Nat.card (inverse K H) = Nat.card K * Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet K H)

theorem le_inverse (K : AddSubgroup G) (H : AddSubgroup (G ⧸ K)) : K ≤ inverse K H := by
  intro u hu
  change (u : G ⧸ K) ∈ H
  rw [(QuotientAddGroup.eq_zero_iff u).mpr hu]
  exact H.zero_mem

structure Tour (D : Finset G) (K : AddSubgroup G) (p : ℕ → G) : Prop where
  start : p 0 = 0
  inside : ∀ i < Nat.card K, p i ∈ K
  simple : ∀ i < Nat.card K, ∀ j < Nat.card K, p i = p j → i = j
  step : ∀ i, i+1 < Nat.card K → p (i+1) - p i ∈ D

theorem Tour.starting (D : Finset G) : Tour D ⊥ (fun _ => 0) := by
  refine ⟨rfl,fun _ _ => AddSubgroup.zero_mem _,?_,?_⟩
  · rw [AddSubgroup.card_bot]
    omega
  · rw [AddSubgroup.card_bot]
    omega

private theorem next_index (i m : ℕ) (pos : 0 < m) :
    (i % m = m-1 ∧ (i+1) % m = 0 ∧ (i+1) / m = i / m + 1) ∨
    ((i+1) % m = i % m + 1 ∧ (i+1) / m = i / m ∧ i % m + 1 < m) := by
  have a := Nat.mod_add_div' i m
  have b := Nat.mod_add_div' (i+1) m
  have c := Nat.mod_lt i pos
  have d := Nat.mod_lt (i+1) pos
  rw [Nat.succ_div] at b ⊢
  by_cases h : m ∣ i+1
  · simp only [h,↓reduceIte,Nat.add_mul,one_mul] at b ⊢
    exact .inl ⟨by omega,by omega,trivial⟩
  · simp only [h,↓reduceIte,Nat.add_zero] at b ⊢
    exact .inr ⟨by omega,trivial,by omega⟩

variable [Finite G]

theorem Tour.larger (old : Tour D K p) (hg : g ∈ D) (miss : g ∉ K) :
    ∃ (L : AddSubgroup G) (q : ℕ → G), K < L ∧ Tour D L q := by
  let m := Nat.card K
  let φ := QuotientAddGroup.mk' K
  let c := AddSubgroup.zmultiples (φ g)
  let L := inverse K c
  have sz : Nat.card L = addOrderOf (φ g) * m := by
    rw [inverse_card,Nat.mul_comm]
    exact congrArg (· * m) (Nat.card_zmultiples (φ g))
  have lift : K ≤ L := le_inverse K c
  have gt : K < L :=
    lt_of_le_not_ge lift fun h => miss (h (show g ∈ L from AddSubgroup.mem_zmultiples (φ g)))
  have mp : 0 < m := Nat.card_pos
  let u := p (m-1)+g
  let q (i : ℕ) := (i/m) • u + p (i%m)
  have old_zero (i : ℕ) (hi : i < m) : φ (p i) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (old.inside i hi)
  have classq (i : ℕ) : φ (q i) = (i/m) • φ g := by
    dsimp only [q,u]
    rw [map_add,map_nsmul,map_add,old_zero _ (by omega),zero_add,
      old_zero _ (Nat.mod_lt i mp),add_zero]
  refine ⟨L,q,gt,?_,?_,?_,?_⟩
  · simp [q,old.start]
  · intro i _
    change φ (q i) ∈ c
    rw [classq]
    exact c.nsmul_mem (AddSubgroup.mem_zmultiples _) _
  · intro i hi j hj eq
    rw [sz] at hi hj
    have e := congrArg φ eq
    rw [classq,classq] at e
    have same : i/m = j/m := nsmul_injOn_Iio_addOrderOf
      ((Nat.div_lt_iff_lt_mul mp).mpr hi) ((Nat.div_lt_iff_lt_mul mp).mpr hj) e
    dsimp only [q] at eq
    rw [same] at eq
    have r := old.simple _ (Nat.mod_lt i mp) _ (Nat.mod_lt j mp) (add_left_cancel eq)
    exact (Nat.mod_add_div' i m).symm.trans (by rw [r,same,Nat.mod_add_div'])
  · intro i _
    dsimp only [q]
    rcases next_index i m mp with ⟨last,hzero,carry⟩|⟨inc,stay,lt⟩
    · rw [last,hzero,carry,old.start,add_zero,add_smul,one_smul]
      dsimp only [u]
      convert hg using 1
      abel
    · rw [inc,stay,add_sub_add_left_eq_sub]
      exact old.step _ lt

theorem Tour.finish {K : AddSubgroup G} {p : ℕ → G} (t : Tour D K p) :
    ∃ (L : AddSubgroup G) (q : ℕ → G), (∀ g ∈ D, g ∈ L) ∧ Tour D L q := by
  by_cases done : ∀ g ∈ D, g ∈ K
  · exact ⟨K,p,done,t⟩
  push Not at done
  obtain ⟨g,hg,h⟩ := done
  obtain ⟨L,q,lt,u⟩ := t.larger hg h
  exact Tour.finish u
termination_by Nat.card G - Nat.card K
decreasing_by
  have lt' := AddSubgroup.card_lt_of_lt lt
  have le : Nat.card L ≤ Nat.card G := Nat.card_le_card_of_injective
    (fun z : L => (z:G)) Subtype.val_injective
  omega

theorem directed_tour (D : Finset G) :
    ∃ (L : AddSubgroup G) (q : ℕ → G), (∀ g ∈ D, g ∈ L) ∧ Tour D L q :=
  (Tour.starting D).finish

end ModularGame.Reserve
