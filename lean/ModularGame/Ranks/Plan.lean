import ModularGame.Ranks.Blocks
import ModularGame.Ranks.Level

/-!
# Partitions by one level of the chain

The induction reserves a factor r for the number of copies of
the present group in the ambient group. At the root r is one.
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution
universe v

variable {G K H : Type v} [AddCommGroup G] [AddCommGroup K] [AddCommGroup H]
  [Fintype G] [Fintype K] [Fintype H] {h c d e r u : ℕ} {I : Type} [Fintype I]

structure Plan (L : Ladder G h c) (r u : ℕ) (I : Type) (H : Type v)
    [Fintype I] [AddCommGroup H] [Fintype H] where
  f : H →+ G
  g : G
  period : ℕ
  level : Level L f g period
  v : I → G
  k : I → ℕ
  count : r * Fintype.card I ≤ u
  width_ok : ∀ i, 0 < k i ∧ k i ≤ period
  even : ∀ i j, k i ≤ k j + 1
  budget : ∀ i, (u+1) * (k i * Fintype.card H) ≤ 4*r * Fintype.card G
  cover : ∀ x : G, ∃! i, x ∈ Cell f g (v i) (k i)
  segment : ∀ i, ∃ a b, b ≤ Fintype.card G ∧ Cell f g (v i) (k i) = interval L a b

theorem Plan.small {L : Ladder G h c} (P : Plan L r u I H) (i : I) :
    u * (P.k i * Fintype.card H) ≤ 4*r * Fintype.card G :=
  (Nat.mul_le_mul_right _ (Nat.le_succ u)).trans (P.budget i)

def Plan.unit (L : Ladder G h c) (rp : 0 < r) (low : r ≤ u) (high : u ≤ r) :
    Plan L r u Unit G where
  f := AddMonoidHom.id _
  g := 0
  period := 1
  level := Level.base L
  v := fun _ => 0
  k := fun _ => 1
  count := by simpa using low
  width_ok := fun _ => ⟨by decide,le_rfl⟩
  even := fun _ _ => by decide
  budget := by
    intro _
    rw [one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  cover := fun x => ⟨(),by rw [unit_cell]; exact Set.mem_univ _,fun _ _ => rfl⟩
  segment := by
    intro _
    refine ⟨0,Fintype.card G,le_rfl,?_⟩
    rw [unit_cell]
    ext x
    simp [interval]

def Plan.embed {L : Ladder K h c} (P : Plan L (r*d) u I H) (E : Step G K d) :
    Plan (L.more E) r u (Fin d × I) H where
  f := E.incl.comp P.f
  g := E.incl P.g
  period := P.period
  level := P.level.embed E
  v := fun p => E.table (p.1,P.v p.2)
  k := fun p => P.k p.2
  count := by rw [Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]; exact P.count
  width_ok := fun p => P.width_ok p.2
  even := fun i j => P.even i.2 j.2
  budget := by
    intro p
    rw [E.card]
    convert P.budget p.2 using 1
    ring
  cover := by
    intro x
    obtain ⟨⟨j,y⟩,rfl⟩ := E.table.surjective x
    obtain ⟨i,inside,unique⟩ := P.cover y
    refine ⟨(j,i),lift_mem.mpr ⟨rfl,inside⟩,?_⟩
    rintro ⟨l,m⟩ mem
    obtain ⟨eq,other⟩ := lift_mem.mp mem
    exact Prod.ext eq.symm (unique m other)
  segment := by
    rintro ⟨j,i⟩
    obtain ⟨a,b,cap,seg⟩ := P.segment i
    exact ⟨_,_,lift_cap E j cap,lift_interval E j cap seg⟩

end ModularGame.Ranks
