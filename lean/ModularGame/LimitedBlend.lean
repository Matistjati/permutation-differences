import ModularGame.Blend
import ModularGame.Partial

/-!
# Blending a partial list in an arbitrary index type

The deficit argument needs only that the active list has at most n
entries. This version applies equally to sublists and lists extended
by temporary copies. It includes the trace repairing all exceptions
when at least one hole is to be left at the end.
-/
open Finset
noncomputable section
namespace ModularGame.Blend

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype I] [Fintype G]
  [DecidableEq I] {x : I → G} {L : ℕ} {A : Finset I}

theorem limited_error {σ : Equiv.Perm G} {e : G → ℚ}
    (err : Deficit (freq A x) (A.image x) σ e) (size : A.card ≤ Fintype.card G) :
    (A \ keep A x (color σ)).card ≤ 30*(A.image x).card * depth (Fintype.card G) := by
  have one (a : G) : (freq A x a:ℚ) ≤ freq (keep A x (color σ)) x a + e a := by
    rw [keep_count]
    rcases le_total (freq A x a) (freq univ (color σ) a) with small | large
    · rw [min_eq_left small]
      exact le_add_of_nonneg_right (err.1 a)
    rw [min_eq_right large]
    by_cases mem : a ∈ A.image x
    · have total : mass (freq A x) (A.image x) = (A.card:ℚ) := by
        unfold mass
        rw [← Nat.cast_sum,freq_support]
      have h := err.2.2 a mem
      rw [total] at h
      apply le_of_mul_le_mul_left _
        (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card G:ℚ))
      exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
        (add_nonneg (Nat.cast_nonneg _) (err.1 a)))
    · have zero := Nat.eq_zero_of_not_pos (mt freq_pos.mp mem)
      rw [zero,Nat.cast_zero]
      exact add_nonneg (Nat.cast_nonneg _) (err.1 a)
  have h := sum_le_sum (s:=univ) (fun d _ => one d)
  rw [sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,freq_sum,freq_sum] at h
  have upper := h.trans (add_le_add_right err.2.1 _)
  have nat : A.card ≤ (keep A x (color σ)).card +
      30*(A.image x).card * depth (Fintype.card G) := by exact_mod_cast upper
  rw [card_sdiff_of_subset (show keep A x (color σ) ⊆ A from filter_subset _ _)]
  omega

theorem limited (x : I → G) (A : Finset I) (few : (A.image x).card < L)
    (size : A.card ≤ Fintype.card G) :
    ∃ (M : Matching I G) (z : ℕ), Build x A M z ∧ M.Valid x ∧ M.used ⊆ A ∧
      (A \ M.used).card ≤ maximumMissed (Fintype.card G) L ∧ z ≤ cost (Fintype.card G) L := by
  by_cases h : A = ∅
  · subst A
    exact ⟨_,_,.empty,Matching.empty_valid x,Subset.rfl,by simp,Nat.zero_le _⟩
  have pos := card_pos.mpr ((nonempty_iff_ne_empty.mpr h).image x)
  obtain ⟨σ,z,e,tree,err⟩ :=
    approximate (freq A x) pos (fun _ ha => freq_pos.mpr ha)
  obtain ⟨M,ok,used,assigned⟩ := attach A x σ
  refine ⟨M,_,.combine tree used assigned,ok,?_,?_,?_⟩
  · rw [used]
    exact filter_subset _ _
  · rw [used]
    exact (limited_error err size).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few.le))
  · exact tree.cost.trans (Nat.add_le_add (Nat.mul_le_mul_left _ few.le)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left few.le _)))

def Repaired (x : I → G) (A : Finset I) (N : Matching I G) (z : ℕ) :=
  ∃ M c d, Build x A M c ∧ M.Valid x ∧ M.used ⊆ A ∧
    Matching.Exec x M N d ∧ N.used = A ∧ z = c+d

def repairCost (n L : ℕ) := cost n L + maximumMissed n L * n

theorem complete_partial (x : I → G) (A : Finset I) (few : (A.image x).card < L)
    (lt : A.card < Fintype.card G) :
    ∃ N z, Repaired x A N z ∧ N.Valid x ∧ N.used = A ∧ z ≤ repairCost (Fintype.card G) L := by
  obtain ⟨M,c,build,ok,sub,miss,cost⟩ := limited x A few lt.le
  obtain ⟨N,d,run,eq,_⟩ := Matching.partial_run ok sub lt
  have le : d ≤ maximumMissed (Fintype.card G) L * Fintype.card G := by
    have e := run.cost_le ok
    rw [eq,← card_sdiff_add_card_eq_card sub,Nat.add_mul] at e
    exact (Nat.le_of_add_le_add_right e).trans (Nat.mul_le_mul_right _ miss)
  exact ⟨N,c+d,⟨M,c,d,build,ok,sub,run,eq,rfl⟩,run.valid ok,eq,Nat.add_le_add cost le⟩

end ModularGame.Blend
