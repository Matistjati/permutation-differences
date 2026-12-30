import ModularGame.DenseCost

/-!
# Realize all but a designated set of L² occurrences
-/
open Finset
noncomputable section
namespace ModularGame.Dense
variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M N : Matching I G}
  {R Y : Finset I} {x : I → G} {L : ℕ}

inductive Run (L : ℕ) (x : I → G) :
    Finset I → Matching I G → Matching I G → ℕ → ℕ → Prop
  | stop (M : Matching I G) : Run L x ∅ M M 0 0
  | step {M N : Matching I G} {Y C D : Finset I} {S : Finset G} {h : G}
      {B : Finset (Triple I G)} {c z : ℕ}
      (hs : S ⊆ M.holes) (hc : C ⊆ Y) (ps : S.card = L^2) (cc : C.card = min Y.card (L^2))
      (best : ∀ u, (qualified S C x u).card ≤ (qualified S C x h).card)
      (sub : D ⊆ qualified S C x h) (cap : D.card ≤ batchCap L Y.card)
      (lim : D.card ≤ limit S) (scan : Scan (accept x h) D S B) (all : indices B = D)
      (rest : Run L x (Y \ D) (Matching.runBatch x h M B.toList) N c z) :
      Run L x Y M N (M.batchWork x h B + c)
        (charge (Fintype.card G) L Y.card D.card (M.batchWork x h B) + z)

def totalUnit (n L : ℕ) := 2*(1536*L)*(Nat.log 2 n + 1)*(36*n)

theorem from_remaining (windows : Windows x L) (size : CubeScale (Fintype.card G) L)
    (two : 2 ≤ L^2) (card : Fintype.card I = Fintype.card G) (keep : R.card = L^2)
    {Y : Finset I} {M : Matching I G} (ok : M.Valid x)
    (pend : M.pending = R ∪ Y) (dis : Disjoint R Y) :
    ∃ (N : Matching I G) (c z : ℕ), Run L x Y M N c z ∧ Matching.Exec x M N c ∧
      N.pending = R ∧ z ≤ rank (1536*L) Y.card * (36 * Fintype.card G) := by
  by_cases done : Y = ∅
  · subst Y
    exact ⟨M, 0, 0, .stop _, .nil _, by simpa using pend, Nat.zero_le _⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr done)
  have pl := size.pos
  have cnt : M.holes.card = Y.card+L^2 := by
    rw [← ok.pending_holes card, pend, card_union_of_disjoint dis, keep, add_comm]
  obtain ⟨S, hs, C, hc, ps, cc, sums_le, targets_le⟩ := windows M.holes Y cnt pos
  obtain ⟨h, D, B, best, sub, cap, lim, scan, all, gain⟩ :=
    select size (by omega) ps cc sums_le targets_le (cap_lower size Y.card)
  have dy : D ⊆ Y := sub.trans ((filter_subset _ _).trans hc)
  have hd : D ⊆ M.pending := dy.trans (by rw [pend]; exact subset_union_right)
  have diff := card_sdiff_add_card_eq_card dy
  let K := Matching.runBatch x h M B.toList
  have pend' : K.pending = R ∪ (Y \ D) := by
    rw [show K.pending = _ from scan.pending_after ok (same x h) hd hs, all, pend]
    ext i
    have rd : i ∈ R → i ∉ D := fun hi he => disjoint_left.mp dis hi (dy he)
    simp only [mem_sdiff, mem_union]
    tauto
  obtain ⟨exe, paths, _, _, _⟩ := scan.execute ok (same x h) hd hs
  have small : (Y \ D).card < Y.card := by
    by_contra! e
    rw [show D.card = 0 by omega, mul_zero] at gain
    omega
  obtain ⟨N, c, z, rest, e, final, cost⟩ :=
    from_remaining windows size two card keep (exe.valid ok) pend'
      (Disjoint.mono_right sdiff_subset dis)
  have gain' : Y.card ≤ 1536*L*(Y.card-(Y \ D).card) := by
    rwa [show Y.card - (Y \ D).card = D.card by omega]
  have drop := rank_decrease (by positivity) pos small.le gain'
  have rn := card_le_univ M.holes
  rw [cnt] at rn
  have first := charge_le size rn cap (paths.trans ok.card_used_le)
  refine ⟨N, _, _, .step hs hc ps cc best sub cap lim scan all rest, exe.trans e, final, ?_⟩
  have hdrop := Nat.mul_le_mul_right (36*Fintype.card G)
    (show rank (1536*L) (Y \ D).card + 1 ≤ rank (1536*L) Y.card from drop)
  rw [Nat.succ_mul] at hdrop
  omega
termination_by Y.card
decreasing_by exact small

/-- The window assumption for an indexed group is purely combinatorial.
The cyclic version is discharged by cyclic_windows. -/
theorem realize (windows : Windows x L) (size : CubeScale (Fintype.card G) L)
    (two : 2 ≤ L^2) (card : Fintype.card I = Fintype.card G) (keep : R.card = L^2) :
    ∃ (N : Matching I G) (c z : ℕ), Run L x Rᶜ (Matching.empty I G) N c z ∧
      Matching.Exec x (Matching.empty I G) N c ∧ N.Valid x ∧ N.pending = R ∧
      z ≤ totalUnit (Fintype.card G) L := by
  have ok := Matching.empty_valid x
  have pend : (Matching.empty I G).pending = R ∪ Rᶜ := by
    rw [Matching.empty_pending, union_compl]
  obtain ⟨N, c, z, run, exe, final, cost⟩ :=
    from_remaining windows size two card keep ok pend disjoint_compl_right
  have pl := size.pos
  have mx := rank_bound (show 0 < 1536*L by positivity) ((card_le_univ Rᶜ).trans card.le)
  exact ⟨N, c, z, run, exe, exe.valid ok, final, cost.trans (Nat.mul_le_mul_right _ mx)⟩

end ModularGame.Dense
