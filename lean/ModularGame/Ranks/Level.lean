import ModularGame.Ranks.Rows

/-!
# A level of a possibly nonsplit chain

The origin and offset in locate are the first element and first
rank of the coset containing v. The base case d=1 handles n=1
and the partition into singleton cells.
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution
universe u

variable {G K H : Type u} [AddCommGroup G] [AddCommGroup K] [AddCommGroup H]
  [Fintype G] [Fintype K] [Fintype H] {h c d e : ℕ}

structure Level (L : Ladder G h c) (f : H →+ G) (g : G) (d : ℕ) : Prop where
  positive : 0 < d
  faithful : NoRepeat f g d
  carry : ∃ t, d • g = f t
  locate : ∀ v, ∃ (origin : G) (off j : ℕ) (z : H),
    j < d ∧ v = origin+j • g+f z ∧ d * Fintype.card H + off ≤ Fintype.card G ∧
    ∀ a b, a ≤ b → b ≤ d → Cell f g (origin+a • g) (b-a) =
      interval L (a*Fintype.card H + off) (b*Fintype.card H + off)

theorem unit_cell (G : Type u) [AddCommGroup G] :
    Cell (AddMonoidHom.id G) 0 0 1 = Set.univ := by
  ext x
  exact iff_of_true ⟨0,by decide,x,by simp⟩ (Set.mem_univ _)

theorem Level.base (L : Ladder G h c) :
    Level L (AddMonoidHom.id G) 0 1 := by
  refine ⟨by decide,?_,⟨0,by simp⟩,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    simp at e
    exact Prod.ext (Subsingleton.elim _ _) e
  intro v
  refine ⟨0,0,0,v,by decide,by simp,by simp,?_⟩
  intro a b ab be
  by_cases eq : a=b
  · subst b
    ext x
    simp [Cell,interval]
  rw [show a=0 by omega,show b=1 by omega,zero_smul,add_zero,Nat.sub_zero,unit_cell]
  ext x
  simp [interval]

theorem Level.top (L : Ladder K h c) (E : Step G K d) :
    Level (L.more E) E.incl E.g d := by
  refine ⟨by have := E.two; omega,top_norepeat E,⟨_,E.wrap⟩,?_⟩
  intro v
  obtain ⟨⟨i,x⟩,rfl⟩ := E.table.surjective v
  refine ⟨0,0,i.val,x,i.isLt,by rw [zero_add,E.entry],by rw [add_zero,E.card],?_⟩
  intro a b _ endpt
  rw [zero_add,top_interval L E _ endpt,add_zero,add_zero,Nat.mul_comm a,Nat.mul_comm b]

theorem Level.embed {L : Ladder K h c} {f : H →+ K} {g : K} (P : Level L f g d)
    (E : Step G K e) : Level (L.more E) (E.incl.comp f) (E.incl g) d := by
  obtain ⟨t,carry⟩ := P.carry
  refine ⟨P.positive,lift_norepeat E P.faithful,⟨t,by rw [← map_nsmul,carry]; rfl⟩,?_⟩
  intro v
  obtain ⟨⟨i,x⟩,rfl⟩ := E.table.surjective v
  obtain ⟨y,off,j,z,jd,rep,cap,hits⟩ := P.locate x
  refine ⟨E.table (i,y),off+Fintype.card K*i.val,j,z,jd,?_,?_,?_⟩
  · rw [lift_eq,rep]
  · rw [← Nat.add_assoc]
    exact lift_cap E i cap
  intro a b ab be
  have within := (Nat.add_le_add_right (Nat.mul_le_mul_right (Fintype.card H) be) off).trans cap
  have eq : E.table (i,y)+a • E.incl g=E.table (i,y+a • g) := by
    rw [E.entry,E.entry,map_add,map_nsmul,add_assoc]
  rw [eq,lift_interval E i within (hits a b ab be),Nat.add_assoc,Nat.add_assoc (b*_)]

end ModularGame.Ranks
