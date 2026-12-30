import ModularGame.Convolution.Codes
import ModularGame.Convolution.Approx

/-!
# Shared root preparation over the chain

There is one block per old character at a given level. Each block
has 4d entries. It can be shared among all calls on different
cosets of that level and between the forward and adjoint passes.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Convolution
universe u

variable {G K : Type u} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
  {h c d p w : ℕ}

namespace Step
variable (E : Step G K d)

def preparedBy (L : Ladder K h c) (p : ℕ) (χ : Dual K) : Block d where
  pre j := approxRoot p (2*(d*Fintype.card K))
    (2*L.codes.query χ E.carry*j.val+Fintype.card K*j.val^2)
  post t := approxRoot p (2*d) (t.val^2)
  mid r := conj (approxRoot p (2*d) (gap d r.val))

omit [Fintype G] in
theorem prepare_digits (L : Ladder K h c) (p : ℕ) (χ : Dual K) :
    E.prepare p χ=E.preparedBy L p χ := by
  simp only [preparedBy,L.codes_valid.1,prepare,twistCode]

theorem angle_size (E : Step G K d) (χ : Dual K) (j : Fin d) :
    2*E.twistCode χ*j.val+Fintype.card K*j.val^2 ≤ 3*(Fintype.card G)^2 := by
  have t := (code χ E.carry).isLt.le
  have low : E.twistCode χ * j.val ≤ Fintype.card G := by
    rw [twistCode,E.card,mul_comm d]
    exact Nat.mul_le_mul t j.isLt.le
  have n : j.val ≤ Fintype.card G := by
    rw [E.card]
    exact j.isLt.le.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have old : Fintype.card K*j.val ≤ Fintype.card G := by
    rw [E.card,mul_comm]
    exact Nat.mul_le_mul_right _ j.isLt.le
  have hi := Nat.mul_le_mul old n
  have pow := Nat.le_mul_of_pos_right (Fintype.card G) (show 0 < Fintype.card G from Fintype.card_pos)
  linarith only [hi,pow,low]

theorem gap_size (r : Fin (2*d)) : gap d r.val ≤ d^2 := by
  unfold gap
  rcases le_total d r.val with le|le
  · rw [Nat.sub_eq_zero_of_le le,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact Nat.pow_le_pow_left (by omega) _
  rw [Nat.sub_eq_zero_of_le le,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact Nat.pow_le_pow_left (by omega) _

end Step

namespace Ladder

def roots (L : Ladder G h c) : ℕ := by
  induction L with
  | base _ => exact 0
  | @more G K _ _ _ _ h c d prev E n => exact n+Fintype.card (Dual K)*(4*d)

theorem root_count (L : Ladder G h c) : L.roots+4=4*c := by
  induction L with
  | base _ => rfl
  | @more G K _ _ _ _ h c d prev E ih =>
    change prev.roots+Fintype.card (Dual K)*(4*d)+4=_
    simp only [Dual,AddChar.card_eq,E.card]
    linarith only [ih]

theorem preparation (L : Ladder G h c) (size : Fintype.card G ≤ 2^w) :
    L.roots ≤ 8*Fintype.card G ∧
    L.codes.build ≤ 2*w*Fintype.card G ∧ L.codes.space ≤ 2*Fintype.card G := by
  have bill := L.codes_valid
  have bound := L.sizes.2
  exact ⟨by have := L.root_count; omega,
    bill.2.2.1.trans ((Nat.mul_le_mul (L.height size)
      (show c ≤ 2*Fintype.card G by omega)).trans_eq (by ring)),bill.2.2.2.trans (by omega)⟩

end Ladder
end ModularGame.Convolution
