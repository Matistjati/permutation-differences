import ModularGame.Reserve.Direct

/-!
# Which construction applies at a node

The split uses the multiplicities of the current list, with no
reference to the answers of any future recursive calls.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {n L T w Λ M F : ℕ}

def Heavy (x : I → G) (L : ℕ) :=
  ∃ Y : Finset G, Y.card ≤ L ∧ Fintype.card G ≤ (∑ g ∈ Y, freq univ x g)*L

def Brief (x : I → G) (T w Λ L M : ℕ) :=
  ∃ F, Size (Fintype.card G) T w Λ L M F ∧ Fintype.card G ≤ 4*(light univ x F).card ∧
    startHoles F L ≤ 2*L

def Extended (x : I → G) (T w Λ L M : ℕ) :=
  ∃ F S, Setup x S T w Λ L M F ∧ L/64 ≤ S.card ∧ 2*L < startHoles F L

omit [DecidableEq I] [AddCommGroup G] in
theorem Base.split (h : Base (Fintype.card G) T w Λ L M) (x : I → G)
    (size : Fintype.card I = Fintype.card G) :
    Heavy x L ∨ Fintype.card G ≤ 2*(light univ x M).card := by
  have two := h.tall
  exact mass_split x univ (by omega : 2 ≤ L) ((card_univ).trans size)
    (by rw [mul_comm]; exact h.cutoff)

omit [DecidableEq I] in
theorem Base.middle (h : Base (Fintype.card G) T w Λ L M)
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (positive : Fintype.card G ≤ 2*(light univ x M).card) :
    Brief x T w Λ L M ∨ Extended x T w Λ L M := by
  rcases quantile h.lower positive with short | ⟨F,lo,hi,many,high⟩
  · have s : Size (Fintype.card G) T w Λ L M (L^2) := ⟨h,le_rfl,h.lower⟩
    exact .inl ⟨_,s,short,Nat.le_of_mul_le_mul_right
      (s.initial_denom.trans_eq (by ring)) h.lp⟩
  have s : Size (Fintype.card G) T w Λ L M F := ⟨h,lo.le,hi⟩
  rcases le_or_gt (startHoles F L) (2*L) with done|more
  · exact .inl ⟨_,s,many,done⟩
  obtain ⟨S,card,values⟩ := temporary_targets high s.heavy_mass h.mp
  exact .inr ⟨_,S,⟨s,size,zero,many,by omega,values⟩,card.ge,more⟩

end ModularGame.Reserve
