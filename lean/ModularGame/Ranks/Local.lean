import ModularGame.Ranks.Sums
import ModularGame.Convolution.Main

/-!
# Exact convolution inside a part of the partition
-/
noncomputable section
namespace ModularGame.Ranks.Plan
open Convolution
universe v

variable {G H : Type v} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  {I : Type} [Fintype I] {h c u : ℕ} {L : Ladder G h c}
  (P : Plan L 1 u I H) (i : I) {w a : ℕ} {x y : G → ℤ}

theorem order : P.k i * Fintype.card H ≤ Fintype.card G := by
  rw [← (P.part_size i).1]
  refine le_trans (Set.ncard_le_ncard (Set.subset_univ (P.part i))) ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]

theorem volume {m t : ℕ} (limit : t ≤ m * (P.k i * Fintype.card H)) :
    u*t ≤ 4*m*Fintype.card G := by
  calc
    _ ≤ u * (m * (P.k i * Fintype.card H)) := Nat.mul_le_mul_left _ limit
    _ = m * (u * (P.k i * Fintype.card H)) := by ring
    _ ≤ m * (4*1*Fintype.card G) := Nat.mul_le_mul_left _ (P.small i)
    _ = _ := by ring

theorem convolution [DecidableEq G] (size : 4*Fintype.card G ≤ 2^w)
    (sx : Supported x (P.part i)) (sy : Supported y (P.part i))
    (hx : ∀ z, (x z).natAbs ≤ (Fintype.card G)^a)
    (hy : ∀ z, (y z).natAbs ≤ (Fintype.card G)^a) :
    letI : NeZero (P.k i) := ⟨(P.width_ok i).1.ne'⟩
    let p := (2*a+14)*w^2
    let X := pad (P.k i) P.f P.g (P.v i) x
    let Y := pad (P.k i) P.f P.g (P.v i) y
    ∃ ℓ c, ∃ M : Ladder H ℓ c,
      let A := M.column (P.k i)
      let job := A.product w p (w*a) X Y
      u * Fintype.card (ZMod (2*P.k i) × H) ≤ 8*Fintype.card G ∧
      fold (key P.f P.g (P.v i+P.v i)) (A.compute w p (w*a) X Y) = conv x y ∧
      u * job.slots ≤ 1152*w*Fintype.card G ∧
      u * job.bits ≤ 1152*w*Fintype.card G*capacity w (w*a) p := by
  let _ : NeZero (P.k i) := ⟨(P.width_ok i).1.ne'⟩
  intro p X Y
  obtain ⟨ℓ,c,⟨M⟩⟩ := ladder H
  refine ⟨ℓ,c,M,?_⟩
  intro A job
  have gp : 0 < Fintype.card G := Fintype.card_pos
  have wp : 0 < w := by
    by_contra! h
    rw [show w=0 by omega,pow_zero] at size
    omega
  have bound : Fintype.card G ^ a ≤ 2^(w*a) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have small := (Nat.mul_le_mul_left 4 (P.order i)).trans size
  have bx : Input (w*a) x := fun z => (hx z).trans bound
  have by' : Input (w*a) y := fun z => (hy z).trans bound
  obtain ⟨len,eq,slots,bits⟩ :=
    cell_convolution M (P.no_repeat i) small (precision_square a wp) sx sy bx by'
  refine ⟨P.volume i len.le,eq,?_,?_⟩
  · convert P.volume i slots using 1
    ring
  exact (Nat.mul_le_mul_left u bits).trans (by
    rw [← Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ (P.volume i (le_refl _))) ?_
    apply le_of_eq
    ring)

end ModularGame.Ranks.Plan
