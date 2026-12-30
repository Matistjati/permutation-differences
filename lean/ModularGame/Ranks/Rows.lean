import ModularGame.Ranks.Cells
import ModularGame.Ranks.Mirror

/-!
# Cells in one digit and embeddings of lower cells
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution
universe u

variable {G K H : Type u} [AddCommGroup G] [AddCommGroup K] [AddCommGroup H]
  {h c d a b k : ℕ} {E : Step G K d} {f : H →+ K} {v g x : K} {i j : Fin d}

theorem top_mem (endpt : b ≤ d) :
    E.table (i,x) ∈ Cell E.incl E.g (a • E.g) (b-a) ↔ a ≤ i.val ∧ i.val < b := by
  constructor
  · rintro ⟨l,hl,z,eq⟩
    let j : Fin d := ⟨a+l,by omega⟩
    have same : E.table (j,z) = E.table (i,x) := by
      rw [E.entry]
      dsimp only [j]
      rwa [add_smul]
    have : a+l=i.val := congrArg (fun p => p.1.val) (E.table.injective same)
    omega
  rintro ⟨lo,hi⟩
  exact ⟨i.val-a,by omega,x,by rw [← add_smul,Nat.add_sub_of_le lo,E.entry]⟩

theorem top_norepeat (E : Step G K d) : NoRepeat E.incl E.g d := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  apply E.table.injective
  rwa [E.entry,E.entry]

theorem lift_eq (E : Step G K d) (i : Fin d) (v g : K) (f : H →+ K) (t : ℕ) (z : H) :
    E.table (i,v)+t • E.incl g+(E.incl.comp f) z = E.table (i,v+t • g+f z) := by
  rw [E.entry,E.entry,AddMonoidHom.comp_apply,map_add,map_add,map_nsmul]
  abel_nf

theorem lift_mem :
    E.table (i,x) ∈ Cell (E.incl.comp f) (E.incl g) (E.table (j,v)) k ↔
      i=j ∧ x ∈ Cell f g v k := by
  constructor
  · rintro ⟨t,ht,z,e⟩
    rw [lift_eq] at e
    have same := E.table.injective e
    exact ⟨(congrArg Prod.fst same).symm,t,ht,z,congrArg Prod.snd same⟩
  rintro ⟨rfl,t,ht,z,rfl⟩
  exact ⟨t,ht,z,lift_eq _ _ _ _ _ _ _⟩

theorem lift_norepeat (E : Step G K d) (inj : NoRepeat f g k) :
    NoRepeat (E.incl.comp f) (E.incl g) k := by
  intro p q eq
  apply inj
  apply E.injective
  simp only [map_add,map_nsmul]
  exact eq

variable [Fintype K] [Fintype G] {L : Ladder K h c}

theorem top_interval (L : Ladder K h c) (E : Step G K d) (a : ℕ) (endpt : b ≤ d) :
    Cell E.incl E.g (a • E.g) (b-a) = interval (L.more E) (Fintype.card K*a) (Fintype.card K*b) := by
  ext y
  obtain ⟨⟨i,x⟩,rfl⟩ := E.table.surjective y
  rw [top_mem endpt]
  simp only [interval,Set.mem_ofPred_eq,Ladder.rank_entry]
  rw [← not_lt (b:=Fintype.card K*a),row_lt (L.rank x).isLt,
    row_lt (L.rank x).isLt,not_lt]

theorem shifted {n a b i j y : ℕ} (size : y < n) (cap : b ≤ n) :
    a+n*j ≤ y+n*i ∧ y+n*i < b+n*j ↔ i=j ∧ a ≤ y ∧ y < b := by
  rcases lt_trichotomy i j with h|h|h
  · have := (row_lt size).mpr h
    omega
  · subst i; omega
  have bound := Nat.mul_le_mul_left n h
  rw [Nat.mul_succ] at bound
  omega

theorem lift_interval (E : Step G K d) (i : Fin d) (endpt : b ≤ Fintype.card K)
    (seg : Cell f g v k = interval L a b) :
    Cell (E.incl.comp f) (E.incl g) (E.table (i,v)) k = interval (L.more E)
      (a+Fintype.card K*i.val) (b+Fintype.card K*i.val) := by
  ext y
  obtain ⟨⟨j,x⟩,rfl⟩ := E.table.surjective y
  rw [lift_mem,seg]
  simp only [interval,Set.mem_ofPred_eq,Ladder.rank_entry,
    shifted (L.rank x).isLt endpt,Fin.val_inj]

theorem lift_cap (E : Step G K d) (i : Fin d) (endpt : b ≤ Fintype.card K) :
    b+Fintype.card K*i.val ≤ Fintype.card G := by
  rw [E.card]
  have bound := Nat.mul_le_mul_right (Fintype.card K) i.isLt
  rw [Nat.succ_mul,Nat.mul_comm i.val] at bound
  omega

end ModularGame.Ranks
