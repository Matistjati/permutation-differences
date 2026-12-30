import ModularGame.Ranks.Decomposition

/-!
# Descending into the two boundary rows
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution
universe u

def bill (h n a b : ℕ) :=
  1 + (if a=0 then 0 else 2*h) + (if b=n then 0 else 2*h)

theorem bill_one (h n a b : ℕ) : 1 ≤ bill h n a b := by
  unfold bill
  omega

theorem bill_same {h n N a b s t : ℕ} (left : a=0 → s=0) (right : b=N → t=n) :
    bill h n s t ≤ bill (h+1) N a b := by
  unfold bill
  split_ifs <;> omega

theorem bill_two {h n N a b s t : ℕ} (part : ¬ (a=0 ∧ b=N)) (left : a=0 → s=0)
    (right : b=N → t=n) :
    bill h n s n + 1 + bill h n 0 t ≤ bill (h+1) N a b := by
  simp only [bill,ite_true]
  split_ifs <;> omega

variable {G K : Type u} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
  {h c d a b t s : ℕ}

theorem split_bill (L : Ladder K h c) (E : Step G K d)
    (ih : ∀ a b, a ≤ b → b ≤ Fintype.card K → Cover L a b (bill h (Fintype.card K) a b))
    (i j : Fin d) (low : s < Fintype.card K) (high : t ≤ Fintype.card K)
    (inc : s+Fintype.card K*i.val < t+Fintype.card K*j.val) :
    Cover (L.more E) (s+Fintype.card K*i.val) (t+Fintype.card K*j.val)
      (bill (h+1) (Fintype.card G) (s+Fintype.card K*i.val) (t+Fintype.card K*j.val)) := by
  let n := Fintype.card K
  have cap := lift_cap E j (le_refl n)
  have left : s+Fintype.card K*i.val=0 → s=0 := by omega
  have right : t+Fintype.card K*j.val=Fintype.card G → t=Fintype.card K := by
    unfold n at cap
    omega
  by_cases all : s+Fintype.card K*i.val=0 ∧ t+Fintype.card K*j.val=Fintype.card G
  · rw [all.1,all.2]
    exact .mono (Cover.full _) (bill_one _ _ _ _)
  have le : i.val ≤ j.val := by
    by_contra! h
    have := Nat.mul_le_mul_left (Fintype.card K) h
    rw [Nat.mul_succ] at this
    omega
  rcases le.eq_or_lt with same|apart
  · have eq := Fin.ext same
    subst j
    exact .mono ((ih s t (by omega) high).embed E i) (bill_same left right)
  have first := (ih s n low.le le_rfl).embed E i
  have middle := Cover.rows L E apart j.isLt.le
  have last := (ih 0 t (Nat.zero_le _) high).embed E j
  rw [Nat.zero_add] at last
  rw [Nat.mul_succ,Nat.add_comm (Fintype.card K*i.val) (Fintype.card K)] at middle
  exact .mono (.join (.join first middle) last) (bill_two all left right)

end ModularGame.Ranks
