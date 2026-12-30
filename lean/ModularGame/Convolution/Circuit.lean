import ModularGame.Convolution.Pipeline

/-!
# Size, charge and correctness of the recursive transforms

Both directions use exactly 48 h N digit slots over all packed
multiplications. The report also accounts for the growth of the
dyadic scale and of the magnitude of intermediate values.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution
universe u

variable {G K : Type u} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
  {h c d p q a w : ℕ}

theorem Step.smaller (E : Step G K d) (size : 2*Fintype.card G ≤ 2^w) :
    2*Fintype.card K ≤ 2^w ∧ 2*d ≤ 2^w := by
  have grow := E.grow
  have le : d ≤ Fintype.card G := by
    rw [E.card]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  omega

namespace Ladder

theorem run_valid (L : Ladder G h c) (size : 2*Fintype.card G ≤ 2^w) (p : ℕ)
    {f : G → ℂ} (hx : ∀ x, Box q a (f x)) :
    Report (q+h*den p) (a+h*growth w) w (48*h*Fintype.card G)
      (forward (L.matrix p) f) (L.run w p q a f) := by
  induction L with
  | @base G _ _ one =>
    rw [zero_mul,zero_mul,add_zero,add_zero]
    exact ⟨fun χ => (single_forward one f χ).symm,fun _ => hx 0,
      by rw [mul_zero,zero_mul]; rfl,Nat.zero_le _⟩
  | @more G K _ _ _ _ h c d prev E ih =>
    obtain ⟨small,block⟩ := E.smaller size
    let left := fun j => prev.run w p q a (fun x => f (E.table (j,x)))
    have old (j : Fin d) : Report (q+h*den p) (a+h*growth w) w (48*h*Fintype.card K)
        (forward (prev.matrix p) (fun x => f (E.table (j,x)))) (left j) :=
      ih small (fun x => hx _)
    have out (χ : Dual K) := Block.work_valid block (E.prepared p χ) (fun j => (old j).box χ)
    rw [show q+(h+1)*den p=q+h*den p+den p by rw [Nat.succ_mul,add_assoc],
      show a+(h+1)*growth w=a+h*growth w+growth w by rw [Nat.succ_mul,add_assoc]]
    apply join_valid (indices:=E.rows) old out (by omega)
    · intro χ t
      rw [matrix_more,E.factor_forward]
      exact sum_congr rfl fun j _ => by rw [(old j).exact]
    simp only [Dual,Fintype.card_fin,AddChar.card_eq,E.card]
    ring

theorem back_valid (L : Ladder G h c) (size : 2*Fintype.card G ≤ 2^w) (p : ℕ)
    {f : Dual G → ℂ} (hx : ∀ x, Box q a (f x)) :
    Report (q+h*den p) (a+h*growth w) w (48*h*Fintype.card G)
      (adjoint (L.matrix p) f) (L.back w p q a f) := by
  induction L generalizing q a with
  | @base G _ _ one =>
    rw [zero_mul,zero_mul,add_zero,add_zero]
    exact ⟨fun x => (single_adjoint one f x).symm,fun _ => hx 0,
      by rw [mul_zero,zero_mul]; rfl,Nat.zero_le _⟩
  | @more G K _ _ _ _ h c d prev E ih =>
    obtain ⟨small,block⟩ := E.smaller size
    have old (χ : Dual K) := Block.work_valid block (E.prepared p χ).reverse
      (fun t => hx (E.rows (χ,t)))
    have out (j : Fin d) := ih small (fun χ => (old χ).box j)
    rw [show q+(h+1)*den p=q+den p+h*den p by rw [Nat.succ_mul]; omega,
      show a+(h+1)*growth w=a+growth w+h*growth w by rw [Nat.succ_mul]; omega]
    apply join_valid (indices:=E.table) old out (by omega)
    · intro j x
      rw [matrix_more,E.factor_adjoint]
      unfold adjoint
      exact sum_congr rfl fun χ _ => by simp only [(old χ).exact]
    simp only [Dual,Fintype.card_fin,AddChar.card_eq,E.card]
    ring

end Ladder
end ModularGame.Convolution
