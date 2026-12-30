import ModularGame.DensePairs

/-!
# Quantitative dense selection for either side of the threshold
-/
open Finset
noncomputable section
namespace ModularGame.Dense
variable {I G : Type*} [DecidableEq G] [AddCommGroup G]
  {S : Finset G} {C : Finset I} {x : I → G} {h : G} {L n r : ℕ}

theorem enough_limit (two : 2 ≤ S.card) :
    S.card * S.card ≤ 16 * (sums S).card * limit S := by
  have hk := sums_pos two
  have pp : 0 < S.offDiag.card := by
    rw [pair_count]
    exact Nat.mul_pos (by omega) (by omega)
  have he : S.offDiag.card ≤ limit S * (8*(sums S).card) :=
    (quota_range pp (by positivity)).1
  calc
    _ ≤ S.card * (2*(S.card-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * S.offDiag.card := by rw [pair_count]; ring
    _ ≤ 2 * (limit S * (8*(sums S).card)) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

private theorem scale_gain {k j : ℕ} (size : CubeScale n L)
    (support : max r (L^2) * k ≤ 12*n*L^2)
    (supply : min r (L^2) * L^2 ≤ 16*k*j) :
    r ≤ 1536*L*j := by
  have pl := size.pos
  have minmax : max r (L^2)*min r (L^2) = r*L^2 := by
    rcases le_total r (L^2) with e | e
    · rw [max_eq_right e, min_eq_left e, mul_comm]
    · rw [max_eq_left e, min_eq_right e]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L^4 by positivity)
  calc
    _ = (max r (L^2)*min r (L^2))*L^2 := by rw [minmax]; ring
    _ = max r (L^2) * (min r (L^2)*L^2) := mul_assoc _ _ _
    _ ≤ max r (L^2) * (16*k*j) := Nat.mul_le_mul_left _ supply
    _ = 16 * (max r (L^2)*k) * j := by ring
    _ ≤ 16 * (12*n*L^2) * j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ support)
    _ ≤ 16 * (12*(8*L^3)*L^2) * j := by
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size.upper)))
    _ = _ := by ring

theorem selection_size {cap : ℕ} (size : CubeScale n L)
    (two : 2 ≤ S.card) (ps : S.card = L^2) (cc : C.card = min r (L^2))
    (sums_le : max r (L^2) * (sums S).card ≤ 12*n*L^2)
    (targets_le : max r (L^2) * (targets S C x).card ≤ 12*n*L^2)
    (maximizer : ∀ z, (qualified S C x z).card ≤ (qualified S C x h).card)
    (limit_le : r ≤ L*cap) :
    r ≤ 1536*L*min (qualified S C x h).card (min (limit S) cap) := by
  have qa := qualified_count two maximizer
  rw [ps, cc] at qa
  have eq := enough_limit two
  rw [ps] at eq
  have ha := scale_gain size targets_le
    (qa.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 16))))
  have hb := scale_gain size sums_le
    ((Nat.mul_le_mul_right _ (min_le_right r (L^2))).trans eq)
  have hc : r ≤ 1536*L*cap := limit_le.trans (by rw [mul_assoc]; omega)
  simp only [min_def]
  split_ifs <;> assumption

variable [Fintype G] [DecidableEq I]

theorem select {cap : ℕ} (size : CubeScale (Fintype.card G) L)
    (two : 2 ≤ S.card) (ps : S.card = L^2) (cc : C.card = min r (L^2))
    (sums_le : max r (L^2) * (sums S).card ≤ 12*Fintype.card G*L^2)
    (targets_le : max r (L^2) * (targets S C x).card ≤ 12*Fintype.card G*L^2)
    (limit_le : r ≤ L*cap) :
    ∃ (h : G) (D : Finset I) (B : Finset (Triple I G)),
      (∀ z, (qualified S C x z).card ≤ (qualified S C x h).card) ∧
      D ⊆ qualified S C x h ∧ D.card ≤ cap ∧ D.card ≤ limit S ∧
      Scan (accept x h) D S B ∧ indices B = D ∧ r ≤ 1536*L*D.card := by
  obtain ⟨h, _, max⟩ := exists_max_image univ
    (fun z => (qualified S C x z).card) univ_nonempty
  have best := fun z => max z (mem_univ _)
  have size' := selection_size size two ps cc sums_le targets_le best limit_le
  obtain ⟨D, sub, cnt⟩ := exists_subset_card_eq
    (min_le_left (qualified S C x h).card (min (limit S) cap))
  obtain ⟨B, scan⟩ := scan_exists (accept x h) D S
  exact ⟨h, D, B, best, sub, by omega, by omega, scan,
    realize_all two sub (by omega) scan, by rwa [cnt]⟩

end ModularGame.Dense
