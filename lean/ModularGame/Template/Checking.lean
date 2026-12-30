import ModularGame.Template.Cost

/-!
# Size of the fixed-axis lookup table

Each attempted record at a sampled axis is determined by the
template, first label, and unused destination. The scan charge
covers four passes through its D+1 positions.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G I : Type*} [Fintype I] [DecidableEq G] [AddCommGroup G]
  {σ : Equiv.Perm G} {X R : Finset G} {A : Finset (Core I G)}
  {F : Finset (Rec I G)}

theorem slots (inside : F ⊆ A ×ˢ X) (h : G) :
    (onAxis F (start σ) R h).card ≤ R.card*Fintype.card I*X.card := by
  let f (a : Rec I G) := ((h-start σ a,a.1.1),a.2)
  rw [← card_univ,← card_product,← card_product]
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨hit,mem⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem,mem_univ _⟩,
      (mem_product.mp (inside hit)).2⟩
  intro a _ b _ eq
  obtain ⟨pair,label⟩ := Prod.mk.inj eq
  obtain ⟨same,id⟩ := Prod.mk.inj pair
  exact record_unique id label (sub_right_inj.mp same)

variable [Fintype G] {P : Problem G} {M : State G} {B : Finset G}

theorem inspection_charge (q : Ready P M X) (x : Words P M) (h : G) (i : ℕ) :
    4*(onAxis (all M x P.D (binSet P M B x i) X) (start M.σ) (unused M) h).card*
      (P.D+1) ≤ P.inspect := by
  have inside : all M x P.D (binSet P M B x i) X ⊆ binSet P M B x i ×ˢ X :=
    filter_subset _ _
  have bound := slots (σ:=M.σ) (R:=unused M) inside h
  rw [Fintype.card_fin,q.size,unused_card] at bound
  have cap := bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul q.ok.high q.ok.quota_le))
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 cap)).trans
    (le_of_eq (by unfold Scales.inspect; ring))

end ModularGame.Template
