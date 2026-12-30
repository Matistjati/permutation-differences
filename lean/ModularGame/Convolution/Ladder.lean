import ModularGame.Convolution.Step

/-!
# The cyclic-quotient chain and its digit order

The indices track the number of levels and the total size of all
prefix subgroups. The construction permits any missing element at
each step. It terminates by strict growth of the prefix subgroup.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution
universe u

inductive Ladder : (G : Type u) → [AddCommGroup G] → [Fintype G] → ℕ → ℕ → Type (u+1)
  | base {G : Type u} [AddCommGroup G] [Fintype G] (one : Fintype.card G=1) :
      Ladder G 0 1
  | more {G K : Type u} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
      {h c d : ℕ} (prev : Ladder K h c) (E : Step G K d) :
      Ladder G (h+1) (c+Fintype.card G)

variable {G K : Type u} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
  {h c d : ℕ}

namespace Step
def relabel {Y : Type u} [AddCommGroup Y] (E : Step G K d) (e : G ≃+ Y) : Step Y K d where
  two := E.two
  incl := e.toAddMonoidHom.comp E.incl
  g := e E.g
  carry := E.carry
  wrap := by rw [← map_nsmul,E.wrap]; rfl
  table := E.table.trans e.toEquiv
  entry := by intro i x; simp [E.entry]

def digit (E : Step G K d) (old : K ≃ Fin (Fintype.card K)) : G ≃ Fin (Fintype.card G) :=
  E.table.symm.trans (((Equiv.refl _).prodCongr old).trans
    (finProdFinEquiv.trans (finCongr E.card.symm)))

theorem digit_entry (E : Step G K d) (old : K ≃ Fin (Fintype.card K)) (i : Fin d) (x : K) :
    (E.digit old (E.table (i,x))).val = (old x).val+Fintype.card K*i.val := by
  simp [digit]

end Step
namespace Ladder

def relabel (L : Ladder G h c) (e : G ≃+ K) : Ladder K h c := by
  have eq := Fintype.card_congr e.toEquiv
  cases L with
  | base one => exact .base (eq.symm.trans one)
  | more prev E =>
    rw [eq]
    exact .more prev (E.relabel e)

theorem sizes (L : Ladder G h c) :
    2^h ≤ Fintype.card G ∧ c+1 ≤ 2*Fintype.card G := by
  induction L with
  | base one => simp [one]
  | more prev E ih =>
    rw [pow_succ]
    have := E.grow
    omega

def rank (L : Ladder G h c) : G ≃ Fin (Fintype.card G) := by
  induction L with
  | base _ => exact Fintype.equivFin _
  | more _ E ih => exact E.digit ih

theorem rank_entry (L : Ladder K h c) (E : Step G K d) (i : Fin d) (x : K) :
    ((L.more E).rank (E.table (i,x))).val = (L.rank x).val+Fintype.card K*i.val :=
  E.digit_entry L.rank i x

theorem height (L : Ladder G h c) {w : ℕ} (size : Fintype.card G ≤ 2^w) : h ≤ w :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (L.sizes.1.trans size)

end Ladder

open scoped Classical in
theorem grow (H : AddSubgroup G) {h c : ℕ} (L : Ladder H h c) :
    ∃ h c, Nonempty (Ladder G h c) := by
  by_cases full : H=⊤
  · subst H
    exact ⟨_,_,⟨L.relabel AddSubgroup.topEquiv⟩⟩
  obtain ⟨g,_,new⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr full)
  exact grow (Build.nextGroup H g) (L.more (Build.join H g new))
termination_by Fintype.card G - Fintype.card H
decreasing_by
  have a := (Build.join H g new).grow
  have b := Fintype.card_le_of_injective (Build.nextGroup H g).subtype Subtype.val_injective
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  omega

open scoped Classical in
theorem ladder (G : Type u) [AddCommGroup G] [Fintype G] : ∃ h c, Nonempty (Ladder G h c) := by
  have start (H : AddSubgroup G) (eq : H=⊥) : Fintype.card H=1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨0,fun x => Subtype.ext ?_⟩
    exact AddSubgroup.mem_bot.mp (eq ▸ x.property : x.val ∈ (⊥ : AddSubgroup G))
  have beginAt (H : AddSubgroup G) (eq : H=⊥) : ∃ h c, Nonempty (Ladder G h c) :=
    grow H (.base (start H eq))
  exact beginAt ⊥ rfl

end ModularGame.Convolution
