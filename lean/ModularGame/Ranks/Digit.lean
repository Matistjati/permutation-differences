import ModularGame.Ranks.Intervals

/-!
# Subtraction in a cyclic quotient and its cuts

The leading digit is reversed cyclically. The carry is paid in the
smaller group, so only one recursive reflection is ever needed for
a prefix of the order.
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] {d : ℕ}

def flip (s i : Fin d) : Fin d :=
  if h : i.val ≤ s.val then ⟨s.val-i.val,by omega⟩
  else ⟨s.val+d-i.val,by omega⟩

theorem flip_injective (s : Fin d) : Function.Injective (flip s) := by
  intro i j eq
  have same := congrArg Fin.val eq
  unfold flip at same
  split_ifs at same <;> simp only at same <;> omega

def center (E : Step G K d) (s i : Fin d) (u : K) :=
  if i.val ≤ s.val then u else u-E.carry

theorem subtract (E : Step G K d) (s i : Fin d) (u x : K) :
    E.table (s,u) - E.table (i,x) =
      E.table (flip s i,center E s i u-x) := by
  rw [E.entry,E.entry,E.entry,map_sub]
  by_cases le : i.val ≤ s.val
  · have eq := congrArg (fun t : ℕ => t • E.g) (Nat.sub_add_cancel le)
    rw [add_smul] at eq
    rw [flip,dite_eq_left le,center,ite_eq_left le,← eq]
    abel
  have eq := congrArg (fun t : ℕ => t • E.g)
    (Nat.sub_add_cancel (by omega : i.val ≤ s.val+d))
  rw [add_smul,add_smul,E.wrap] at eq
  rw [flip,dite_eq_right le,center,ite_eq_right le,map_sub]
  have code := eq_sub_of_add_eq eq
  rw [code]
  abel

def digitCuts (s : Fin d) (q : ℕ) : Finset ℕ := {s.val+1,s.val+1-q,s.val+d+1-q}

theorem digit_count (s : Fin d) (q : ℕ) : (digitCuts s q).card ≤ 3 := by
  unfold digitCuts
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (by rw [card_singleton])) 1)

theorem flip_test {s i j : Fin d} {q : ℕ}
    (cut : Cut (digitCuts s q) i.val j.val) :
    (flip s i).val < q ↔ (flip s j).val < q := by
  have side := cut (s.val+1) (by simp [digitCuts])
  have lower := cut (s.val+1-q) (by simp [digitCuts])
  have upper := cut (s.val+d+1-q) (by simp [digitCuts])
  unfold flip
  split_ifs <;> simp only <;> omega

theorem row_lt {i k a b : ℕ} (small : a < k) : a+k*i < k*b ↔ i < b := by
  constructor
  · exact fun lt => lt_of_not_ge (fun ge => lt.not_ge
      ((Nat.mul_le_mul_left k ge).trans (Nat.le_add_left _ _)))
  intro h
  have := Nat.mul_le_mul_left k h
  rw [Nat.mul_succ] at this
  omega

end ModularGame.Ranks
