import ModularGame.DenseSums
import Mathlib.Combinatorics.Hall.Basic

/-!
# Directed edge sets and local degree constraints

Indices distinguish parallel occurrences. A partial permutation
has degree at most one on both sides and equal in- and out-degrees.
A path may also carry disjoint cycles. Appending one extra edge
from its end to its start would give a partial permutation.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

variable {J G : Type*} [DecidableEq G] {u v : J → G}
  {F P Q : Finset J} {a b c x : G} {i : J}

def mark (a x : G) : ℕ := if a=x then 1 else 0

def Degree (u v : J → G) (F : Finset J) (d : ℕ) :=
  ∀ x, freq F u x = freq F v x ∧ freq F u x ≤ d

abbrev Closed (u v : J → G) (F : Finset J) := Degree u v F 1

structure Path (u v : J → G) (a b : G) (F : Finset J) : Prop where
  balance : ∀ x, freq F u x + mark b x = freq F v x + mark a x
  cap : ∀ x, freq F u x + mark b x ≤ 1

theorem mark_le (a x : G) : mark a x ≤ 1 := by unfold mark; split <;> omega
@[simp] theorem mark_self (a : G) : mark a a = 1 := by simp [mark]

theorem freq_left (hi : i ∈ F) (u : J → G) : 0 < freq F u (u i) :=
  freq_pos.mpr (mem_image_of_mem _ hi)

theorem injective_iff : Set.InjOn u ↑F ↔ ∀ x, freq F u x ≤ 1 := by
  constructor
  · intro inj x
    apply card_le_one.mpr
    intro i hi j hj
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  intro cap i hi j hj eq
  exact card_le_one.mp (cap (u j)) i (mem_filter.mpr ⟨hi,eq⟩) j (mem_filter.mpr ⟨hj,rfl⟩)

theorem degree_eq (inj : Set.InjOn u ↑F) (x : G) :
    freq F u x = if x ∈ F.image u then 1 else 0 := by
  have h := injective_iff.mp inj x
  split
  next mem => exact le_antisymm h (freq_pos.mpr mem)
  next out => exact Nat.eq_zero_of_not_pos (mt freq_pos.mp out)

theorem Closed.left (c : Closed u v F) : Set.InjOn u ↑F :=
  injective_iff.mpr (fun x => (c x).2)

theorem Closed.right (c : Closed u v F) : Set.InjOn v ↑F :=
  injective_iff.mpr (fun x => (c x).1.ge.trans (c x).2)

theorem Closed.images (c : Closed u v F) : F.image u = F.image v := by
  ext x
  rw [← freq_pos,← freq_pos,(c x).1]

theorem Closed.make (left : Set.InjOn u ↑F) (right : Set.InjOn v ↑F)
    (same : F.image u = F.image v) : Closed u v F := by
  intro x
  exact ⟨by rw [degree_eq left,degree_eq right,same],injective_iff.mp left _⟩

theorem Path.left (p : Path u v a b F) : Set.InjOn u ↑F :=
  injective_iff.mpr fun x => (Nat.le_add_right _ _).trans (p.cap x)

theorem Path.right (p : Path u v a b F) : Set.InjOn v ↑F :=
  injective_iff.mpr fun x => (Nat.le_add_right _ _).trans
    ((p.balance x).ge.trans (p.cap x))

theorem Path.boundary (p : Path u v a b F) :
    F.image u ⊆ insert a (F.image v) := by
  intro x hx
  by_cases eq : a=x
  · exact mem_insert.mpr (Or.inl eq.symm)
  have e := p.balance x
  rw [show mark a x = 0 by simp [mark,eq],add_zero] at e
  exact mem_insert_of_mem (freq_pos.mp (e ▸ Nat.add_pos_left (freq_pos.mpr hx) _))

theorem reflexive (u v : J → G) (a : G) : Path u v a a ∅ :=
  ⟨fun _ => by simp [freq],fun x => by simpa [freq] using mark_le a x⟩

theorem singleton (u : J → G) (i : J) (x : G) : freq {i} u x = mark (u i) x := by
  rw [freq,card_filter,sum_singleton]
  rfl

theorem Path.single (ne : u i ≠ v i) : Path u v (u i) (v i) {i} := by
  constructor
  · intro x
    rw [singleton u,singleton v,add_comm]
  intro x
  rw [singleton u]
  unfold mark
  split_ifs <;> first | omega | grind

theorem Closed.single (eq : u i = v i) : Closed u v {i} := by
  intro x
  rw [singleton u,singleton v,eq]
  exact ⟨rfl,mark_le _ _⟩

theorem closed_empty (u v : J → G) : Closed u v ∅ := by intro x; simp [freq]

variable [DecidableEq J]

theorem degree_union (dis : Disjoint P Q) (u : J → G) (x : G) :
    freq (P ∪ Q) u x = freq P u x + freq Q u x := by
  rw [freq,filter_union,card_union_of_disjoint]
  · rfl
  apply dis.mono <;> exact filter_subset _ _

theorem degree_diff (sub : P ⊆ F) (u : J → G) (x : G) :
    freq (F \ P) u x + freq P u x = freq F u x := by
  rw [← degree_union sdiff_disjoint,sdiff_union_of_subset sub]

end ModularGame.Hierarchy
