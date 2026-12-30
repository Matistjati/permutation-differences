import ModularGame.Long.Charge

/-!
# The blocking-flow charge fits the trial's allowance

This bound covers a capped routing attempt even when the network
offers no flow of the requested value.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Blocking Flow.Split Samples

variable {G α : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  {D U : Finset G} {Q j B C w L : ℕ} {σ : Equiv.Perm G} {x : α → G}
  {h : G} {z : Draws α U Q j} {V : Multiset (Journey D σ)}

omit [DecidableEq G] [AddCommGroup G] in
theorem routing_allowance (N : Data G) (small : N.D.card ≤ w) (short : N.C ≤ L) :
    N.budget + N.F * L ≤ allowance (Fintype.card G) N.F L w := by
  let slots := Fintype.card G + N.F*L
  have up : Fintype.card G + N.F*N.C ≤ slots := Nat.add_le_add_left (Nat.mul_le_mul_left _ short) _
  have factor : N.factor ≤ 4*(w+1)^2 := by
    have := Nat.pow_le_pow_left (show N.D.card+2 ≤ 2*(w+1) by omega) 2
    simpa [Data.factor,mul_pow] using this
  have spare : N.F*L ≤ slots*(w+1)^2 :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Data.budget allowance
  have le := Nat.mul_le_mul up factor
  unfold slots at le spare
  linarith only [le,spare,Nat.zero_le (N.F*L)]

theorem Delivered.funded (d : Delivered σ x D B C h z V)
    (small : D.card ≤ w) (short : C ≤ L) :
    ∃ (bp : 0 < B) (cp : 0 < C) (P : Multiset (Journey D σ)),
      Done (Blocking.trial D σ x h z bp cp) ((U.card*Q+1)/2) ((U.card*Q+1)/2) P ∧
      V = clear (kept P C) U ∧
      (Blocking.trial D σ x h z bp cp).budget + U.card*Q*L ≤
        allowance (Fintype.card G) (U.card*Q) L w := by
  obtain ⟨bp,cp,P,trace,eq⟩ := d
  exact ⟨bp,cp,P,trace,eq,routing_allowance (Blocking.trial D σ x h z bp cp) small short⟩

end ModularGame.Long
