import ModularGame.Ranks.Boundaries

/-!
# Cell decomposition in an arbitrary rank order
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G] {h c a b w : ℕ}

theorem tiling (L : Ladder G h c) (a b : ℕ) (ab : a ≤ b) (cap : b ≤ Fintype.card G) :
    Cover L a b (bill h (Fintype.card G) a b) := by
  induction L generalizing a b with
  | @base G _ _ one =>
    rcases ab.eq_or_lt with rfl|lt
    · exact .mono .empty (Nat.zero_le _)
    rw [show a=0 by omega,show b=Fintype.card G by omega]
    exact .mono (Cover.full _) (bill_one _ _ _ _)
  | @more G K _ _ _ _ h c d L E ih =>
    rcases ab.eq_or_lt with rfl|lt
    · exact .mono .empty (Nat.zero_le _)
    let n := Fintype.card K
    have np : 0 < n := Fintype.card_pos
    rw [E.card] at cap
    let i : Fin d := ⟨a/n,(Nat.div_lt_iff_lt_mul np).mpr (lt.trans_le cap)⟩
    let j : Fin d := ⟨(b-1)/n,(Nat.div_lt_iff_lt_mul np).mpr (by unfold n; omega)⟩
    have left : a%n+Fintype.card K*i.val = a := Nat.mod_add_div a n
    have right : (b-1)%n+1+Fintype.card K*j.val = b := by
      have e : (b-1)%n+Fintype.card K*j.val = b-1 := Nat.mod_add_div _ _
      omega
    have result := split_bill L E ih i j (Nat.mod_lt a np)
      (Nat.mod_lt (b-1) np) (by rwa [left,right])
    rwa [left,right] at result

theorem tiling_log (L : Ladder G h c) (size : Fintype.card G ≤ 2^w) (ab : a ≤ b)
    (cap : b ≤ Fintype.card G) : Cover L a b (4*w+1) := by
  refine (tiling L a b ab cap).mono ?_
  have := L.height size
  unfold bill
  split_ifs <;> omega

end ModularGame.Ranks
