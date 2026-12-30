import ModularGame.Long.Front
import ModularGame.Long.Outcome
import ModularGame.Reserve.Books

/-!
# Recording withdrawals from all three kinds of reserve

One walk may spend at most j+1 first labels and one last label.
The middle portion uses at most one block. The entire middle block
is retired even when loop erasure uses only a fraction of it.
-/

open Finset
noncomputable section
namespace ModularGame.Reserve
open Long Matching

variable {I G : Type*} [DecidableEq I] {X Z B : Finset I}
  {P : Idx → Finset I} {Y : Finset Idx} {j : ℕ}

def middle (P : Idx → Finset I) (Y : Finset Idx) := Y.biUnion P

def Pays (X Z : Finset I) (P : Idx → Finset I) (Y : Finset Idx) (j : ℕ)
    (B : Finset I) :=
  ∃ A ⊆ X, A.card ≤ j+1 ∧ ∃ C ⊆ Z, C.card ≤ 1 ∧
    ∃ b ∈ Y, B ⊆ A ∪ C ∪ P b

theorem short_pays (ne : Y.Nonempty) (sub : B ⊆ X) (size : B.card ≤ j+1) :
    Pays X Z P Y j B := by
  obtain ⟨b,hb⟩ := ne
  exact ⟨B,sub,size,∅,empty_subset _,by simp,b,hb,
    subset_union_left.trans subset_union_left⟩

theorem long_pays {β : Type*} {b : β → Idx} (inside : ∀ i, b i ∈ Y)
    (paid : ticket X Z (P ∘ b) j B) : Pays X Z P Y j B := by
  obtain ⟨A,sub,sz,v,hv,i,inc⟩ := paid
  refine ⟨A,sub,sz,{v},singleton_subset_iff.mpr hv,(card_singleton _).le,b i,inside i,?_⟩
  intro u hu
  rcases mem_insert.mp (inc hu) with e | old
  · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr e))
  rcases mem_union.mp old with first | mid
  · exact mem_union_left _ (mem_union_left _ first)
  · exact mem_union_right _ mid

structure Withdraw (X Z : Finset I) (P : Idx → Finset I) (Y : Finset Idx) (j δ : ℕ)
    (A C : Finset I) (D : Finset Idx) : Prop where
  first : A ⊆ X
  last : C ⊆ Z
  blocks : D ⊆ Y
  firstPaid : A.card ≤ 2*δ*(j+1)
  lastPaid : C.card ≤ 2*δ
  blocksPaid : D.card ≤ 2*δ

theorem withdrawals {α : Type*} [Fintype α] {δ : ℕ} (size : Fintype.card α ≤ 2*δ)
    {cost : α → Finset I} (pay : ∀ i, Pays X Z P Y j (cost i)) :
    ∃ (A C : Finset I) (D : Finset Idx), Withdraw X Z P Y j δ A C D ∧
      (univ.biUnion cost) ⊆ A ∪ C ∪ middle P D := by
  classical
  have move (i : α) : ∃ (A C : Finset I) (b : Idx), A ⊆ X ∧ A.card ≤ j+1 ∧
      C ⊆ Z ∧ C.card ≤ 1 ∧ b ∈ Y ∧ cost i ⊆ A ∪ C ∪ P b := by
    obtain ⟨A,sub,sz,C,inc,count,b,hb,le⟩ := pay i
    exact ⟨A,C,b,sub,sz,inc,count,hb,le⟩
  choose first last idx sub sz inc count idsub le using move
  refine ⟨univ.biUnion first,univ.biUnion last,univ.image idx,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact biUnion_subset.mpr fun i _ => sub i
  · exact biUnion_subset.mpr fun i _ => inc i
  · exact image_subset_iff.mpr fun i _ => idsub i
  · apply card_biUnion_le.trans
    have cap := sum_le_sum (s:=univ) (fun i _ => sz i)
    rw [sum_const,card_univ,smul_eq_mul] at cap
    exact cap.trans (Nat.mul_le_mul_right _ size)
  · apply card_biUnion_le.trans
    have cap := sum_le_sum (s:=univ) (fun i _ => count i)
    rw [sum_const,card_univ,smul_eq_mul,mul_one] at cap
    exact cap.trans size
  · exact card_image_le.trans (card_univ.trans_le size)
  · intro u hu
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hu
    rcases mem_union.mp (le i hit) with h|h
    · exact mem_union_left _ ((union_subset_union
        (subset_biUnion_of_mem first hi) (subset_biUnion_of_mem last hi)) h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨idx i,mem_image_of_mem _ hi,h⟩)

variable [AddCommGroup G] [Fintype G] [DecidableEq G] {Q N : Matching I G}
  {x : I → G} {w ℓ d : ℕ}

theorem paid_outcome (step : Outcome Q x w ℓ d (Pays X Z P Y j) N) :
    N.Valid x ∧ N.holes.card < Q.holes.card ∧
    Q.holes.card - N.holes.card ≤ ℓ ∧ Q.holes.card ≤ d*(Q.holes.card-N.holes.card) ∧
    (1:ℝ) + Few.credit d N.holes.card ≤ Few.credit d Q.holes.card ∧
    ∃ (A C : Finset I) (D : Finset Idx),
      Withdraw X Z P Y j (Q.holes.card-N.holes.card) A C D ∧
      N.used ⊆ Q.used ∪ (A ∪ C ∪ middle P D) := by
  obtain ⟨M,_,_,same,eq,h⟩ := step
  obtain ⟨S,sz,_,bill,pay,used⟩ := h.paid
  obtain ⟨A,C,D,info,sub⟩ := withdrawals (δ := M.holes.card - N.holes.card)
    (cost := bill) (by rwa [Fintype.card_coe]) pay
  rw [← eq,← same]
  have lt := h.less
  refine ⟨h.valid,h.less,h.cap,h.gain,?_,A,C,D,info,used.trans (union_subset_union
    (Subset.refl _) sub)⟩
  simpa only [Nat.cast_one] using Few.pay (p:=1) (a:=d)
    (show 0 < M.holes.card by omega)
    (show N.holes.card + (M.holes.card - N.holes.card) = M.holes.card by omega)
    (by simpa using h.gain)

end ModularGame.Reserve
