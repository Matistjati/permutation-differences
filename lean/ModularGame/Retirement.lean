import ModularGame.Augment

/-!
# Retiring all extra labels and completing the original list

The input has n original indices and B extra ones. The intermediate
matching can use arbitrary indices of the augmented list, subject only
to the prescribed hole interval and validity for the augmented labels.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {D : Finset G} {A : Finset I}
  {B L u w s : ℕ} {p : Fin B → G} {M : Matching (I ⊕ Fin B) G}

def Finish (x : I → G) (p : Fin B → G) (M : Matching (I ⊕ Fin B) G)
    (a b : I ≃ G) (z c : ℕ) :=
  ∃ N, Trades (augmented x p) (original B univ) M N z ∧ N.Valid (augmented x p) ∧
    N.used.card = M.used.card ∧ Completion N (augmented x p) x a b c

theorem finish (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (big : Fintype.card G < 2^w) (wp : 0 < w) (lp : 0 < L)
    (pad : Padded x univ D p (Fintype.card G) s)
    (ok : M.Valid (augmented x p)) (lo : L ≤ M.holes.card) (hi : M.holes.card ≤ 2*L) :
    ∃ a b z c, Finish x p M a b z c ∧ (∀ i, x i = a i + b i) ∧
      z*L ≤ 2*(Fintype.card G*(3*B+2*s))*w ∧ c ≤ 2*L*Fintype.card G := by
  have originalSize : (original B (univ : Finset I)).card = Fintype.card G := by
    rw [original_count,card_univ,size]
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  obtain ⟨N,z,run,valid,count,le,cost⟩ :=
    total originalSize ok big wp lp lo (pad.bounded M.used)
  have same : N.holes.card = M.holes.card := by
    rw [valid.card_holes,count,ok.card_holes]
  have room (d : G) : amount (augmented x p) N.used d ≤ amount x univ d := by
    rw [← original_amount x p univ d]
    exact le d
  obtain ⟨a,b,c,done,tail⟩ := complete size zero valid (by rw [same]; exact lp.trans_le lo) room
  exact ⟨a,b,z,c,⟨N,run,valid,count,done⟩,done.1,cost,
    tail.trans (Nat.mul_le_mul_right _ (same.le.trans hi))⟩

def Prefix (x : I → G) (p : Fin B → G) (A : Finset I)
    (M : Matching (I ⊕ Fin B) G) :=
  M.Valid (augmented x p) ∧ M.used = (original B A)ᶜ

omit [AddCommGroup G] [DecidableEq G] in
theorem prefix_size (size : Fintype.card I = Fintype.card G) (amount : A.card = B+u) :
    (original B A)ᶜ.card = Fintype.card G - u := by
  rw [card_compl,original_count,Fintype.card_sum,Fintype.card_fin,size,amount]
  omega

theorem prefix_exists (size : Fintype.card I = Fintype.card G) (amount : A.card = B+u)
    (pos : 0 < u) (x : I → G) (p : Fin B → G) :
    ∃ M, Prefix x p A M := by
  have np := Fintype.card_pos (α:=G)
  exact Matching.partial_exists _ _ (by rw [prefix_size size amount]; omega)

theorem Prefix.start (pref : Prefix x p A M) (size : Fintype.card I = Fintype.card G)
    (amount : A.card = B+u) :
    M.holes.card = u ∧ Disjoint M.used (original B A) := by
  constructor
  · rw [pref.1.card_holes,pref.2,prefix_size size amount]
    have le := card_le_univ A
    omega
  · rw [pref.2]
    exact disjoint_compl_left

end ModularGame.Retire
