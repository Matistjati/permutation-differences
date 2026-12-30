import ModularGame.Execution

/-!
# Repairing the uncovered indices after blending
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M N : Matching I G}
  {R : Finset I} {x : I → G}

theorem fill_until (card : Fintype.card I = Fintype.card G) (pos : 0 < R.card)
    {M : Matching I G} (ok : M.Valid x) (sub : R ⊆ M.pending) :
    ∃ (N : Matching I G) (c : ℕ), Exec x M N c ∧ N.pending = R ∧
      c ≤ (M.pending.card - R.card)*Fintype.card G := by
  by_cases eq : M.pending = R
  · exact ⟨M, 0, .nil _, eq, Nat.zero_le _⟩
  have sm : R.card < M.pending.card := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub, Ne.symm eq⟩)
  have miss : 0 < (M.pending \ R).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨i, hi⟩ := card_pos.mp miss
  obtain ⟨todo, outside⟩ := mem_sdiff.mp hi
  have wide : M.used.card + 1 < Fintype.card G := by
    rw [pending, card_compl, card] at sm
    omega
  obtain ⟨s,t,hs,ht,ne⟩ := ok.two_holes wide
  have e := Exec.one ok hs ht ne (mem_pending.mp todo) rfl
  let K := M.extend x (x i+s+t) s t i
  have left : K.pending = M.pending.erase i := pending_extend
  have sub' : R ⊆ K.pending := by
    rw [left]
    intro j hj
    exact mem_erase.mpr ⟨fun h => outside (h ▸ hj), sub hj⟩
  have shrink : K.pending.card = M.pending.card - 1 := by rw [left, card_erase_of_mem todo]
  obtain ⟨N, c, run, end', work⟩ := fill_until card pos (e.valid ok) sub'
  refine ⟨N, _, e.trans run, end', ?_⟩
  have h : (M.path x (x i+s+t) s).card ≤ Fintype.card G :=
    (card_le_card path_subset).trans ok.card_used_le
  rw [show M.pending.card - R.card = 1 + (K.pending.card - R.card) by omega, add_mul, one_mul]
  exact Nat.add_le_add h work
termination_by M.pending.card
decreasing_by rw [shrink]; omega

theorem Valid.finish_le_one (ok : M.Valid x) (card : Fintype.card I = Fintype.card G)
    (last : M.pending.card ≤ 1) (zero : ∑ i, x i = 0) :
    ∃ p q : I ≃ G, (∀ i, q i - p i = x i) ∧
      ∀ i ∈ M.used, p i = M.src i ∧ q i = M.dest x i := by
  by_cases eq : M.pending.card = 1
  · obtain ⟨i, hi⟩ := card_eq_one.mp eq
    exact ok.finish card hi zero
  have empty : M.pending = ∅ := card_eq_zero.mp (by omega)
  have all (i : I) : i ∈ M.used := by
    by_contra hn
    have := mem_pending.mpr hn
    rw [empty] at this
    exact notMem_empty _ this
  have li : Function.Injective M.src := fun i j he => ok.left (all i) (all j) he
  have ri : Function.Injective (M.dest x) := fun i j he => ok.right (all i) (all j) he
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨li,card⟩),
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ri,card⟩),
    ?_, fun _ _ => ⟨rfl,rfl⟩⟩
  intro i
  change M.src i + x i - M.src i = x i
  abel

end ModularGame.Matching
