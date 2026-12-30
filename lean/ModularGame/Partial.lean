import ModularGame.Random

/-!
# Inserting an arbitrary partial list

The exact uniform-pair average gives an inexpensive draw at each
step. Its costs telescope down to any prescribed positive number
of remaining holes. The trace allows an arbitrary finite ambient
index set, including an augmented input.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {x : I → G} {M : Matching I G} {A : Finset I}

def remainder (n m : ℕ) := (n:ℝ)^2/m

theorem cheap_pair (ok : M.Valid x) (two : 1 < M.holes.card) (i : I) :
    ∃ p ∈ M.holes.offDiag,
      M.toll x i p + remainder (Fintype.card G) M.holes.card ≤
        remainder (Fintype.card G) (M.holes.card-1) := by
  have pos := pair_count_pos two
  have nonempty : M.holes.offDiag.Nonempty := card_pos.mp (by exact_mod_cast pos)
  obtain ⟨p,hp,best⟩ := exists_min_image M.holes.offDiag (M.toll x i) nonempty
  have small : (M.toll x i p:ℝ) ≤ M.meanToll x i := by
    rw [meanToll,le_div_iff₀ pos,mul_comm]
    have bound := sum_le_sum (s:=M.holes.offDiag) (fun q hq =>
      (Nat.cast_le.mpr (best q hq) : (M.toll x i p:ℝ) ≤ M.toll x i q))
    rwa [sum_const,nsmul_eq_mul] at bound
  have h := (small.trans (mean_le_quotient ok i two)).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ok.card_used_le) (by positivity))
      (show 0 ≤ (M.holes.card:ℝ)*(M.holes.card-1:ℝ) from mul_nonneg (by positivity)
        (sub_nonneg.mpr (by exact_mod_cast two.le))))
  have m1 : (1:ℝ) < M.holes.card := by exact_mod_cast two
  have m0 : (0:ℝ) < M.holes.card := by linarith
  have m' : 0 < (M.holes.card:ℝ)-1 := by linarith
  refine ⟨p,hp,(add_le_add h le_rfl).trans ?_⟩
  rw [remainder,remainder,Nat.cast_sub two.le,Nat.cast_one]
  exact le_of_eq (by field_simp; ring)

variable [DecidableEq I]

theorem partial_run {M : Matching I G} (ok : M.Valid x) (sub : M.used ⊆ A)
    (lt : A.card < Fintype.card G) :
    ∃ N c, Exec x M N c ∧ N.used = A ∧
      c + remainder (Fintype.card G) M.holes.card ≤ remainder (Fintype.card G)
        (Fintype.card G-A.card) := by
  by_cases done : M.used = A
  · exact ⟨M,0,.nil _,done,by simp [ok.card_holes,done]⟩
  have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,done⟩)
  have miss : 0 < (A \ M.used).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨i,hi⟩ := card_pos.mp miss
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp hi
  have two : 1 < M.holes.card := by rw [ok.card_holes]; omega
  obtain ⟨p,hp,le⟩ := cheap_pair ok two i
  have first := draw_exec ok fresh hp
  have inside : (M.draw x i p).used ⊆ A := insert_subset mem sub
  obtain ⟨N,c,rest,all,cost⟩ := partial_run (first.valid ok) inside lt
  rw [draw_holes ok fresh hp] at cost
  refine ⟨N,_,first.trans rest,all,?_⟩
  rw [Nat.cast_add]
  linarith
termination_by Fintype.card G-M.used.card
decreasing_by rw [draw,extend_used,card_insert_of_notMem fresh]; omega

theorem initial_run (x : I → G) (A : Finset I) (lt : A.card < Fintype.card G) {L : ℕ}
    (wide : Fintype.card G ≤ L*(Fintype.card G-A.card)) :
    ∃ N c, Exec x (empty I G) N c ∧ N.Valid x ∧ N.used = A ∧ c ≤ L*Fintype.card G := by
  obtain ⟨N,c,run,eq,cost⟩ := partial_run (empty_valid x) (empty_subset _) lt
  have le : (c:ℝ) ≤ remainder (Fintype.card G) (Fintype.card G-A.card) := by
    exact (le_add_of_nonneg_right (by unfold remainder; positivity)).trans cost
  have bound : remainder (Fintype.card G) (Fintype.card G-A.card) ≤
      ((L*Fintype.card G:ℕ):ℝ) := by
    rw [remainder,div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt lt)]
    have b : (Fintype.card G)^2 ≤ (L*Fintype.card G)*(Fintype.card G-A.card) := by
      have := Nat.mul_le_mul_right (Fintype.card G) wide
      linarith
    exact_mod_cast b
  exact ⟨N,c,run,run.valid (empty_valid x),eq,Nat.cast_le.mp (le.trans bound)⟩

end ModularGame.Matching
