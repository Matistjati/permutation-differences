import ModularGame.SparseCost

/-!
# Realizing the last floor(m/16) pending indices
-/
open Finset
noncomputable section
namespace ModularGame.Sparse

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M N : Matching I G}
  {R X : Finset I} {x : I → G} {m L : ℕ}

inductive Stage (m L : ℕ) (x : I → G) :
    Finset I → Matching I G → Matching I G → ℕ → Prop
  | stop (M : Matching I G) : Stage m L x ∅ M M 0
  | step {M K N : Matching I G} {X Z : Finset I} {g q c d : ℕ}
      (run : Round m (quota m L) X x M K Z g q c)
      (rest : Stage m L x Z K N d) :
      Stage m L x X M N (roundCharge (Fintype.card G) m g q c + d)

def roundUnit (n L : ℕ) := 110000000*n*L

def stageUnit (n L : ℕ) := (4*(Nat.log 2 n + 1))*roundUnit n L

theorem stage_from (size : CubeScale (Fintype.card G) L) (lo : L ≤ m) (hi : m ≤ L^2)
    (wide : 32 ≤ m) (card : Fintype.card I = Fintype.card G)
    {X : Finset I} {M : Matching I G} (ok : M.Valid x)
    (pend : M.pending = R ∪ X) (dis : Disjoint R X)
    (many : 3*m ≤ 4*R.card) (few : R.card+X.card ≤ m)
    (small : 16*X.card ≤ m) (cap : ∀ z, freq X x z ≤ quota m L) :
    ∃ (N : Matching I G) (z : ℕ),
      Stage m L x X M N z ∧ N.Valid x ∧ N.pending = R ∧
      z ≤ rank 2 X.card * roundUnit (Fintype.card G) L := by
  by_cases done : X = ∅
  · subst X
    exact ⟨M, 0, .stop _, ok, by simpa using pend, Nat.zero_le _⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr done)
  have scale := scale_of_quota size lo hi pos (by omega) cap
  have support : X ⊆ M.pending := pend.symm ▸ subset_union_right
  have eq : M.holes.card = R.card + X.card := by
    rw [← ok.pending_holes card, pend, card_union_of_disjoint dis]
  obtain ⟨K, Z, g, q, c, run, next, sub, half, left, groups, count, paths⟩ :=
    round_exists scale wide small ok support (by omega) (by omega)
  have smaller := card_le_card sub
  have pend' : K.pending = R ∪ Z := by
    rw [left, pend, union_sdiff_cancel_right dis]
  obtain ⟨N, z, rest, good, final, cost⟩ :=
    stage_from size lo hi wide card next pend' (Disjoint.mono_right sub dis)
      many (by omega) (by omega) (fun u => (freq_mono sub x u).trans (cap u))
  have decrease := rank_decrease (by decide : 0 < 2) pos smaller (by omega)
  have charge := round_charge size lo hi rfl groups count paths
  refine ⟨N, _, .step run rest, good, final, ?_⟩
  calc
    _ ≤ roundUnit (Fintype.card G) L + rank 2 Z.card * roundUnit (Fintype.card G) L :=
      Nat.add_le_add charge cost
    _ = (rank 2 Z.card+1)*roundUnit (Fintype.card G) L := by rw [Nat.succ_mul, add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ decrease
termination_by X.card
decreasing_by omega

theorem stage (size : CubeScale (Fintype.card G) L) (lo : L ≤ m) (hi : m ≤ L^2)
    (wide : 32 ≤ m) (card : Fintype.card I = Fintype.card G)
    (ok : M.Valid x) (start : M.pending.card = m)
    (sub : R ⊆ M.pending) (keep : R.card = m - m/16)
    (cap : ∀ z, freq M.pending x z ≤ quota m L) :
    ∃ (N : Matching I G) (z : ℕ),
      Stage m L x (M.pending \ R) M N z ∧ N.Valid x ∧ N.pending = R ∧
      z ≤ stageUnit (Fintype.card G) L := by
  have total := card_sdiff_add_card_eq_card sub
  obtain ⟨N, z, run, good, final, cost⟩ := stage_from size lo hi wide card ok
    (show M.pending = R ∪ (M.pending \ R) by rw [union_comm, sdiff_union_of_subset sub])
    (disjoint_left.mpr fun i hi e => (mem_sdiff.mp e).2 hi) (by omega) (by omega) (by omega)
    (fun u => (freq_mono sdiff_subset x u).trans (cap u))
  have bound : (M.pending \ R).card ≤ Fintype.card G :=
    (card_le_univ _).trans card.le
  exact ⟨N, z, run, good, final, cost.trans (Nat.mul_le_mul_right _
    (rank_bound (by decide : 0 < 2) bound))⟩

end ModularGame.Sparse
