import ModularGame.Convolution.Characters

/-!
# Computing the twist numerators by digit queries

Store a vector of one carry exponent per old character at each
level. A query touches exactly one digit per level, using the
stored vectors. The total initialization charge includes all
queries made while building those vectors.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution
universe u

structure Codes (G : Type*) [AddCommGroup G] where
  query : Dual G → G → ℕ
  height : ℕ
  build : ℕ
  space : ℕ

variable {G K : Type u} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
  {h c d : ℕ}

namespace Step

def init (E : Step G K d) (old : Codes K) : Codes G :=
  let v := fun χ => old.query χ E.carry
  { query := fun ψ x =>
      let r := E.rows.symm ψ
      let z := E.table.symm x
      ((v r.1 + Fintype.card K*r.2.val)*z.1.val + d*old.query r.1 z.2) % Fintype.card G
    height := old.height+1
    build := old.build + Fintype.card (Dual K)*(old.height+1)
    space := old.space + Fintype.card (Dual K) }

theorem init_apply (E : Step G K d) (old : Codes K)
    (ok : ∀ χ x, old.query χ x = (code χ x).val) (ψ : Dual G) (x : G) :
    (E.init old).query ψ x=(code ψ x).val := by
  obtain ⟨⟨χ,t⟩,rfl⟩ := E.rows.surjective ψ
  obtain ⟨⟨i,y⟩,rfl⟩ := E.table.surjective x
  simp only [init,Equiv.symm_apply_apply,ok,E.next_code,twistCode]

theorem twist_small (E : Step G K d) (χ : Dual K) (t : Fin d) :
    E.twistCode χ + Fintype.card K*t.val < Fintype.card G := by
  have b := (code χ E.carry).isLt
  have m := Nat.mul_le_mul_left (Fintype.card K) (show t.val+1 ≤ d from t.isLt)
  rw [Nat.mul_succ,mul_comm _ d] at m
  rw [E.card,twistCode]
  omega

theorem code_small (E : Step G K d) (χ : Dual K) (t j : Fin d) (x : K) :
    (E.twistCode χ+Fintype.card K*t.val)*j.val + d*(code χ x).val ≤ (Fintype.card G)^2 := by
  have up : d ≤ Fintype.card G := by
    rw [E.card]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have h := Nat.mul_le_mul_right j.val (E.twist_small χ t).le
  have a : d*(code χ x).val ≤ Fintype.card G := by
    rw [E.card]
    exact Nat.mul_le_mul_left _ (code χ x).isLt.le
  calc
    _ ≤ Fintype.card G*j.val+Fintype.card G := Nat.add_le_add h a
    _ = Fintype.card G*(j.val+1) := by ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ (j.isLt.trans_le up)

end Step
namespace Ladder

def codes (L : Ladder G h c) : Codes G := by
  induction L with
  | base _ => exact ⟨fun _ _ => 0,0,0,0⟩
  | more _ E ih => exact E.init ih

theorem codes_valid (L : Ladder G h c) :
    (∀ χ x, L.codes.query χ x = (code χ x).val) ∧
    L.codes.height=h ∧ L.codes.build ≤ h*c ∧ L.codes.space ≤ c := by
  induction L with
  | @base G _ _ one =>
    refine ⟨?_,rfl,Nat.zero_le _,Nat.zero_le _⟩
    intro χ x
    change 0=_
    have := (code χ x).isLt
    omega
  | @more G K _ _ _ _ h c d prev E ih =>
    rw [show (prev.more E).codes = E.init prev.codes from rfl]
    obtain ⟨ok,eq,work,space⟩ := ih
    refine ⟨E.init_apply _ ok,by simp [Step.init,eq],?_,?_⟩
    · simp only [Step.init,eq,Dual,AddChar.card_eq]
      have high := Nat.mul_le_mul_right (h+1) E.grow
      have low := Nat.le_mul_of_pos_right (Fintype.card G) (Nat.succ_pos h)
      linarith only [high,low,work,Nat.zero_le c]
    simp only [Step.init,Dual,AddChar.card_eq]
    have := E.grow
    omega

end Ladder
end ModularGame.Convolution
