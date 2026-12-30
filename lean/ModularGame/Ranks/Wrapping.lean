import ModularGame.Ranks.Level

/-!
# Reading a translated cell as two possibly empty rank intervals

The intervals are ordered by rank and disjoint, including when
wrapping or when the cell fills the entire coset.
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution

universe u
variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  [Fintype G] [Fintype H] {h c d : ℕ} {L : Ladder G h c}
  {f : H →+ G} {g : G}

def Bands (L : Ladder G h c) (S : Set G) :=
  ∃ a b p q, a ≤ b ∧ b ≤ p ∧ p ≤ q ∧ q ≤ Fintype.card G ∧
    S = interval L a b ∪ interval L p q

theorem Level.bands (P : Level L f g d) (v : G) (k : ℕ) :
    Bands L (Cell f g v k) := by
  obtain ⟨t,carry⟩ := P.carry
  obtain ⟨y,off,j,z,jd,rep,cap,hits⟩ := P.locate v
  rw [rep,same_cell,saturate P.positive carry]
  generalize he : min k d = l
  have ld : l ≤ d := he ▸ min_le_right _ _
  let pos := fun i : ℕ => i*Fintype.card H + off
  have mono : Monotone pos := fun _ _ hab => Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hab) off
  rcases le_or_gt (j+l) d with nowrap|wrap
  · have one := hits j (j+l) (by omega) nowrap
    rw [Nat.add_sub_cancel_left] at one
    refine ⟨pos j,pos (j+l),pos (j+l),pos (j+l),mono (by omega),le_rfl,le_rfl,
      (mono nowrap).trans cap,?_⟩
    rw [one]
    ext x
    simp [interval,pos]
  let p := j+l-d
  have pj : p ≤ j := by unfold p; omega
  have sum : l=d-j+p := by unfold p; omega
  have two := hits 0 p (Nat.zero_le _) (pj.trans jd.le)
  rw [zero_smul,add_zero,Nat.sub_zero] at two
  have one := hits j d jd.le le_rfl
  have jump : y+j • g+(d-j) • g = y+f t := by
    rw [add_assoc,← add_smul,Nat.add_sub_of_le jd.le,carry]
  refine ⟨pos 0,pos p,pos j,pos d,mono (Nat.zero_le _),mono pj,mono jd.le,cap,?_⟩
  rw [sum,join_cell,jump,same_cell,one,two,Set.union_comm]

end ModularGame.Ranks
