import ModularGame.Reserve.Dyadic
import ModularGame.Reserve.Lists

/-!
# Discarding used blocks

A serial stage spends at most one block on each accepted trial.
The quotient branch may spend more blocks. It maintains a separate
budget for each dyadic width. An unsuccessful trial spends none.
-/

open Finset
namespace ModularGame.Reserve

inductive Pattern
  | serial
  | dyadic
  deriving DecidableEq

namespace Pattern
def row (L Λ : ℕ) := (range (blockCount L Λ)).image (Prod.mk 0)

def ids (F L w Λ : ℕ) : Pattern → Finset Idx
  | .serial => row L Λ
  | .dyadic => table F L w

def funded (L Λ k m : ℕ) (D : Finset Idx) : Pattern → Prop
  | .serial => D.card + k ≤ blockCount L Λ
  | .dyadic => ∀ i, (D ∩ cell i).card ≤ 4*2^i - 2*m

def draw (m : ℕ) (F : Finset Idx) : Pattern → Prop
  | .serial => F.card = 1
  | .dyadic => F ⊆ cell (level m) ∧ F.card = m

variable {n T w Λ L M F k m j : ℕ} {D Y B : Finset Idx} {b : Pattern}

theorem row_size (L Λ : ℕ) : (row L Λ).card = blockCount L Λ := by
  rw [row,card_image_of_injective,card_range]
  intro j k h
  exact congrArg Prod.snd h

theorem start (L Λ m : ℕ) (b : Pattern) :
    funded L Λ (blockCount L Λ) m ∅ b := by cases b <;> simp [funded]

theorem back (h : funded L Λ (k+1) m D b) : funded L Λ k m D b := by
  cases b with
  | serial => unfold funded at *; omega
  | dyadic => exact h

theorem pick (a : Size n T w Λ L M F) (more : 2*L < m) (le : m ≤ startHoles F L)
    (h : funded L Λ (k+1) m D b) :
    ∃ Y ⊆ ids F L w Λ b \ D, draw m Y b := by
  cases b with
  | serial =>
    have small : D.card < (row L Λ).card := by rw [row_size]; unfold funded at h; omega
    obtain ⟨i,hi,miss⟩ := outside small
    exact ⟨{i},singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,miss⟩),card_singleton _⟩
  | dyadic =>
    let i := level m
    have ub : m ≤ 2*2^i := (level_bounds (by have := a.lp; omega : 1 < m)).2
    have paid : (D ∩ cell i).card ≤ 4*2^i-2*m := h i
    have eq := card_sdiff_add_card_inter (cell i) D
    rw [inter_comm,cell_size] at eq
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show m ≤ (cell i \ D).card by omega)
    have incl := cell_sub (a.active le more)
    refine ⟨Y,?_,sub.trans sdiff_subset,sz⟩
    intro u hu
    exact mem_sdiff.mpr ⟨incl (mem_sdiff.mp (sub hu)).1,(mem_sdiff.mp (sub hu)).2⟩

theorem advance (h : funded L Λ (k+1) m D b) (take : draw m Y b) (sub : B ⊆ Y)
    (mp : 1 < m) (less : j < m) (paid : B.card ≤ 2*(m-j)) :
    funded L Λ k j (D ∪ B) b := by
  cases b with
  | serial =>
    have le := card_le_card sub
    have cap := card_union_le D B
    unfold funded draw at *
    omega
  | dyadic =>
    intro i
    have prev := h i
    rw [union_inter_distrib_right]
    by_cases same : i = level m
    · subst i
      have le := (level_bounds mp).2
      have ub := (card_union_le (D ∩ cell (level m)) (B ∩ cell (level m))).trans
        (Nat.add_le_add_left (card_le_card inter_subset_left) _)
      omega
    · have dis : Disjoint B (cell i) :=
        (cell_disjoint (Ne.symm same)).mono_left (sub.trans take.1)
      rw [disjoint_iff_inter_eq_empty.mp dis,union_empty]
      exact prev.trans (Nat.sub_le_sub_left (by omega) _)

end Pattern
end ModularGame.Reserve
