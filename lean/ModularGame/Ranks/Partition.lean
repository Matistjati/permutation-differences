import ModularGame.Ranks.Plan

/-!
# The level for an arbitrary partition budget

The first level with r ≤ u < rd has d digits in each of r copies.
It uses ⌊u/r⌋ equal or nearly equal blocks in each copy.
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution
universe v

variable {G K : Type v} [AddCommGroup G] [AddCommGroup K]
  [Fintype G] [Fintype K] {h c d r u : ℕ}

def Plan.top (L : Ladder K h c) (E : Step G K d)
    (rp : 0 < r) (low : r ≤ u) (high : u < r*d) :
    Plan (L.more E) r u (Fin (u/r)) K := by
  have qp := (Nat.one_le_div_iff rp).mpr low
  have qd := ((Nat.div_lt_iff_lt_mul rp).mpr (show u < d*r by rwa [Nat.mul_comm])).le
  refine {
    f := E.incl
    g := E.g
    period := d
    level := Level.top L E
    v := fun j => start d (u/r) j.val • E.g
    k := fun j => width d (u/r) j.val
    count := by rw [Fintype.card_fin]; exact Nat.mul_div_le u r
    width_ok := ?_
    even := fun i j => balanced qp qd i.val j.val
    budget := ?_
    cover := ?_
    segment := ?_ }
  · intro j
    have := start_incr qp qd j.val
    have := start_end (d:=d) qp j
    unfold width
    omega
  · intro j
    rw [E.card,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (width_budget rp low high j.val)
  · intro x
    obtain ⟨⟨i,y⟩,rfl⟩ := E.table.surjective x
    obtain ⟨j,inside,unique⟩ := block_unique qp i
    exact ⟨j,(top_mem (start_end qp j)).mpr inside,
      fun l hl => unique l ((top_mem (start_end qp l)).mp hl)⟩
  intro j
  refine ⟨_,_,?_,top_interval L E _ (start_end qp j)⟩
  rw [E.card,Nat.mul_comm d]
  exact Nat.mul_le_mul_left _ (start_end qp j)

theorem partition_aux (L : Ladder G h c) (rp : 0 < r) (low : r ≤ u)
    (high : u ≤ r * Fintype.card G) :
    ∃ (I : Type) (_ : Fintype I) (H : Type v) (_ : AddCommGroup H) (_ : Fintype H),
      Nonempty (Plan L r u I H) := by
  induction L generalizing r with
  | @base G _ _ one =>
    rw [one,mul_one] at high
    exact ⟨Unit,inferInstance,G,inferInstance,inferInstance,⟨Plan.unit _ rp low high⟩⟩
  | @more G K _ _ _ _ h c d L E ih =>
    rcases lt_or_ge u (r*d) with small|large
    · exact ⟨Fin (u/r),inferInstance,K,inferInstance,inferInstance,⟨Plan.top L E rp low small⟩⟩
    rw [E.card,← mul_assoc] at high
    obtain ⟨I,_,H,_,_,⟨P⟩⟩ := ih (Nat.mul_pos rp (by have := E.two; omega)) large high
    exact ⟨Fin d × I,inferInstance,H,inferInstance,inferInstance,⟨P.embed E⟩⟩

theorem partition (L : Ladder G h c) (up : 0 < u) (small : u ≤ Fintype.card G) :
    ∃ (I : Type) (_ : Fintype I) (H : Type v) (_ : AddCommGroup H) (_ : Fintype H),
      Nonempty (Plan L 1 u I H) :=
  partition_aux L (by decide) up (by simpa)

end ModularGame.Ranks
