import ModularGame.Hierarchy.Main

/-!
# Each trajectory step has a unique assignment

The omitted root packets are represented by a single extra
outcome. This gives a partition for every individual index,
including steps of weight zero.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

def residue (t : Tree) (w : ℕ → ℕ) (r : ℕ) : Block :=
  if r ≤ weight w t.pass then ∅ else t.pass

theorem residue_weight (t : Tree) (w : ℕ → ℕ) (r : ℕ) :
    weight w (residue t w r) = missed t w r := by
  unfold residue missed
  split <;> simp [weight]

def unitAt (i j : ℕ) : ℕ := if j=i then 1 else 0

theorem unitAt_weight (i : ℕ) (F : Block) :
    weight (unitAt i) F = if i ∈ F then 1 else 0 := by
  simp [weight,unitAt]

variable {G : Type*} [DecidableEq G] {D k r i : ℕ}

theorem Build.partition {p : ℕ → G} {t : Tree} (b : Build D p 0 k t) (size : D ≤ 2^k)
    (w : ℕ → ℕ) (hi : i < D) (r : ℕ) :
    (∑ l ∈ range (k+2), total (emitted t w k r l) (weight (unitAt i))) +
      (if i ∈ residue t w r then 1 else 0) = 1 := by
  have line (l : ℕ) (hl : l ∈ range (k+1)) :
      total (emitted t w k r l) (weight (unitAt i)) = total (t.row l) (weight (unitAt i)) := by
    rw [emitted,ite_eq_right (mem_range.mp hl).ne]
  have account := b.account (unitAt i)
  rw [segment_root size,unitAt_weight,unitAt_weight,ite_eq_left (mem_range.mpr hi)] at account
  rw [sum_range_succ,sum_congr rfl line,add_assoc]
  simp only [emitted,ite_true,residue]
  split <;> simpa [total,unitAt_weight] using account

variable [Fintype G] [AddCommGroup G] {M : State G} {g : G → ℕ}

namespace Plan

def owns (p : Plan M g D r) (s : G) (i : ℕ) : Option (Packet G) → Prop
  | none => i ∈ residue (p.trees s) (p.W s) r
  | some a => a.2.1 = s ∧ i ∈ p.batch a

instance (p : Plan M g D r) (s : G) (i : ℕ) (a : Option (Packet G)) :
    Decidable (p.owns s i a) := by
  cases a <;> unfold owns <;> infer_instance

variable {p : Plan M g D r}

theorem row_owns (p : Plan M g D r) (s : G) (i l : ℕ) :
    (∑ j ∈ nodes (p.row l), if p.owns s i (some ⟨l,j⟩) then 1 else 0) =
      total (p.row l s) (weight (unitAt i)) := by
  rw [nodes,sum_sigma,sum_eq_single s]
  · have eq (j : ℕ) (_ : j ∈ range (p.row l s).length) :
        (if p.owns s i (some ⟨l,⟨s,j⟩⟩) then 1 else 0) =
          weight (unitAt i) (lookup (p.row l s) j) := by
      simp [owns,unitAt_weight,batch,block]
    rw [sum_congr rfl eq,lookup_sum]
  · intro u _ ne
    simp [owns,ne]
  simp

theorem Valid.unique (v : p.Valid) (s : G) (hi : i < D) :
    ∃! a, a ∈ p.pile ∧ p.owns s i a := by
  have h : (p.pile.filter (p.owns s i)).card = 1 := by
    rw [card_filter,pile,sum_insert (by simp),sum_image (Option.some_injective _ |>.injOn),
      packets,sum_sigma,add_comm]
    simp only [row_owns]
    exact (v.forest s).partition v.size (p.W s) hi r
  obtain ⟨a,eq⟩ := card_eq_one.mp h
  exact ⟨a,mem_filter.mp (by rw [eq]; exact mem_singleton_self _),fun b hb =>
    mem_singleton.mp (eq ▸ (mem_filter.mpr hb : b ∈ p.pile.filter (p.owns s i)))⟩

open scoped Classical in
def owner (p : Plan M g D r) (s : G) (i : ℕ) :=
  if h : ∃! a, a ∈ p.pile ∧ p.owns s i a then Classical.choose h else none

theorem Valid.owner_mem (v : p.Valid) (s : G) (hi : i < D) :
    p.owner s i ∈ p.pile ∧ p.owns s i (p.owner s i) := by
  rw [owner,dite_eq_left (v.unique s hi)]
  exact (Classical.choose_spec (v.unique s hi)).1

theorem Valid.owner_iff (v : p.Valid) (s : G) (hi : i < D) {a : Option (Packet G)}
    (ha : a ∈ p.pile) : p.owner s i = a ↔ p.owns s i a :=
  ⟨fun eq => eq ▸ (v.owner_mem s hi).2,fun h => (v.unique s hi).unique
    (v.owner_mem s hi) ⟨ha,h⟩⟩

end Plan
end ModularGame.Hierarchy
