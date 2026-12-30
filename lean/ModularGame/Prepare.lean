import ModularGame.Choice

/-!
# Preparing a large subset of holes

A group chooses starts greedily using updated costs. Its chosen paths
can all be reversed afterwards by the same reflection.
-/
open Finset
noncomputable section
namespace ModularGame.Energy

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {P A : Finset G} {X : Finset I} {x : I → G} {v : G} {m b j : ℕ}

inductive Greedy (m : ℕ) (X : Finset I) (x : I → G) :
    Finset G → Finset G → Finset G → Prop
  | nil (P A : Finset G) : Greedy m X x P A ∅
  | step {P A T : Finset G} {v : G} (hv : v ∈ A)
      (low : ∀ u ∈ A, phi m P X x v ≤ phi m P X x u)
      (rest : Greedy m X x (insert v P) (A.erase v) T) :
      Greedy m X x P A (insert v T)

theorem greedy_exists (scale : Scale m b X x) (ok : Controlled m b P X x)
    (dis : Disjoint A P) (many : 3*m ≤ 4*(A.card+P.card))
    (small : P.card + j ≤ m/2) {spent : ℕ} (limit : spent+j ≤ b)
    (total : ∑ u ∈ A, phi m P X x u ≤ (2*b+4*spent)*X.card*m^2) :
    ∃ T ⊆ A, T.card = j ∧ Greedy m X x P A T ∧ Controlled m b (P ∪ T) X x := by
  induction j generalizing P A spent with
  | zero => exact ⟨∅, empty_subset _, rfl, .nil _ _, by simpa using ok⟩
  | succ j ih =>
    have bound : ∑ u ∈ A, phi m P X x u ≤ 6*b*X.card*m^2 := by
      exact total.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    obtain ⟨v, hv, low, le⟩ := scale.pick (by omega) bound
    have fresh := disjoint_left.mp dis hv
    have ok' := ok.insert scale (by omega) fresh le
    have dis' : Disjoint (A.erase v) (insert v P) := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨ne, ha⟩ := mem_erase.mp hz
      exact disjoint_left.mp dis ha ((mem_insert.mp hz').resolve_left ne)
    have ca := card_erase_of_mem hv
    have cp := card_insert_of_notMem fresh
    have total' : ∑ u ∈ A.erase v, phi m (insert v P) X x u ≤
        (2*b+4*(spent+1))*X.card*m^2 := by
      calc
        _ ≤ _ := scale.remaining (by omega) fresh A
        _ ≤ (2*b+4*spent)*X.card*m^2 + 4*X.card*m^2 := Nat.add_le_add_right total _
        _ = _ := by ring
    obtain ⟨T, ht, ct, steps, grow⟩ := ih ok' dis' (by omega) (by omega)
      (spent := spent+1) (by omega) total'
    have hno : v ∉ T := fun hv' => (mem_erase.mp (ht hv')).1 rfl
    refine ⟨insert v T, insert_subset hv (ht.trans (erase_subset _ _)), ?_,
      .step hv low steps, ?_⟩
    · rw [card_insert_of_notMem hno, ct]
    · rw [union_insert, ← insert_union]
      exact grow

variable {M N : Matching I G}

theorem prepare_group (scale : Scale m b X x) (ok : M.Valid x) (hp : P ⊆ M.holes)
    (many : 3*m ≤ 4*M.holes.card) (few : M.holes.card ≤ m)
    (controlled : Controlled m b P X x) (small : P.card + j ≤ m/2) (limit : j ≤ b) :
    ∃ (h : G) (f : G → G) (T : Finset G) (N : Matching I G) (c : ℕ),
      M.Pairing x h f ∧ T ⊆ (M.holes \ P).image f ∧ T.card = j ∧
      Greedy m X x P ((M.holes \ P).image f) T ∧
      Matching.Changes x h M N c ∧ c ≤ M.used.card ∧
      P ∪ T ⊆ N.holes ∧ (P ∪ T).card = P.card + j ∧ Controlled m b (P ∪ T) X x := by
  obtain ⟨h, bound⟩ := scale.start_bound ok few (by omega : P.card ≤ m)
  obtain ⟨f, pair⟩ := Matching.pairing_exists ok h
  let A := (M.holes \ P).image f
  have large : 3*m ≤ 4*(A.card+P.card) := by
    have hinj : Set.InjOn f (↑(M.holes \ P) : Set G) :=
      fun a ha b hb => pair.inj ok (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
    rw [show A.card = _ from card_image_iff.mpr hinj, card_sdiff_add_card_eq_card hp]
    exact many
  have sub : A ⊆ M.starts x h := by
    rw [← pair.image ok]
    exact image_subset_image sdiff_subset
  have total : ∑ u ∈ A, phi m P X x u ≤ (2*b+4*0)*X.card*m^2 := by
    simpa using (sum_le_sum_of_subset sub).trans bound
  obtain ⟨T, ht, ct, steps, grow⟩ := greedy_exists scale controlled (pair.avoids hp)
    large small (spent := 0) (by omega) total
  obtain ⟨N, c, run, le, holes⟩ := pair.add_starts ok hp ht
  have dis := (Disjoint.mono_left ht (pair.avoids hp)).symm
  exact ⟨h, f, T, N, c, pair, ht, ct, steps, run, le, holes,
    by rw [card_union_of_disjoint dis, ct], grow⟩

/-- A trace of the groups used to prepare a round. Each group handles b
new starts except possibly the last. The annotations count groups and
successful path lookups. -/
inductive Preparation (m b : ℕ) (X : Finset I) (x : I → G) :
    Matching I G → Finset G → Matching I G → Finset G → ℕ → ℕ → Prop
  | stop {M : Matching I G} {P : Finset G} (full : P.card = m/2) :
      Preparation m b X x M P M P 0 0
  | step {M N L : Matching I G} {P T W : Finset G} {h : G} {f : G → G} {c g d : ℕ}
      (need : P.card < m/2) (pair : M.Pairing x h f)
      (ht : T ⊆ (M.holes \ P).image f) (ct : T.card = min b (m/2-P.card))
      (choice : Greedy m X x P ((M.holes \ P).image f) T)
      (move : Matching.Changes x h M N c) (cover : P ∪ T ⊆ N.holes)
      (rest : Preparation m b X x N (P ∪ T) L W g d) :
      Preparation m b X x M P L W (1+g) (c+d)

theorem prepare_from (scale : Scale m b X x) {M : Matching I G} {P : Finset G}
    (ok : M.Valid x) (hp : P ⊆ M.holes) (many : 3*m ≤ 4*M.holes.card)
    (few : M.holes.card ≤ m) (controlled : Controlled m b P X x) (small : P.card ≤ m/2) :
    ∃ (N : Matching I G) (W : Finset G) (g c : ℕ),
      Preparation m b X x M P N W g c ∧
      N.Valid x ∧ N.used = M.used ∧ W ⊆ N.holes ∧ W.card = m/2 ∧ Controlled m b W X x ∧
      g*b + P.card < m/2+b ∧ c ≤ g*M.used.card := by
  by_cases eq : P.card = m/2
  · have := scale.pb
    exact ⟨M, P, 0, 0, .stop eq, ok, rfl, hp, eq, controlled,
      by rw [zero_mul]; omega, Nat.zero_le _⟩
  have pos := scale.pb
  let j := min b (m/2-P.card)
  have lim : j ≤ b := min_le_left _ _
  have small' : P.card+j ≤ m/2 := by unfold j; omega
  obtain ⟨h, f, T, N, c, pair, ht, ct, steps, move, le, cover, cnt, grow⟩ :=
    prepare_group scale ok hp many few controlled small' lim
  have ok' := move.valid ok
  have holes : N.holes.card = M.holes.card := by
    rw [ok'.card_holes, move.used, ok.card_holes]
  have progress : P.card < (P ∪ T).card := by unfold j at cnt; omega
  obtain ⟨L, W, g, d, rest, done, used, sub, full, fine, bound, cost⟩ :=
    prepare_from scale ok' cover (by omega) (by omega) grow (by omega)
  refine ⟨L, W, 1+g, c+d, .step (by omega) pair ht ct steps move cover rest, done,
    used.trans move.used, sub, full, fine, ?_, ?_⟩
  · rw [add_mul, one_mul]
    by_cases large : b ≤ m/2-P.card
    · have : j = b := min_eq_left large
      omega
    · have : j = m/2-P.card := min_eq_right (by omega)
      have gz : g = 0 := by
        by_contra! h
        have := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero h)
        omega
      rw [gz, zero_mul]
      omega
  · rw [add_mul, one_mul]
    rw [move.used] at cost
    exact Nat.add_le_add le cost
termination_by m/2 - P.card
decreasing_by omega

/-- The two energy bounds simultaneously, after fewer than 1+m/(2b)
groups of path reversals. The realized indices are unchanged. -/
theorem prepare (scale : Scale m b X x) (ok : M.Valid x)
    (many : 3*m ≤ 4*M.holes.card) (few : M.holes.card ≤ m) :
    ∃ (N : Matching I G) (P : Finset G) (g c : ℕ),
      Preparation m b X x M ∅ N P g c ∧
      N.Valid x ∧ N.used = M.used ∧ P ⊆ N.holes ∧ P.card = m/2 ∧
      pureEnergy P ≤ 104 * b * m^2 ∧ mixedEnergy P X x ≤ 49 * b * m * X.card ∧
      g*b < m/2+b ∧ c ≤ g*Fintype.card G := by
  obtain ⟨N, P, g, c, run, done, used, sub, full, fine, bound, cost⟩ :=
    prepare_from scale ok (empty_subset _) many few (controlled_empty m b X x) (by simp)
  have pm : P.card ≤ m := by omega
  refine ⟨N, P, g, c, run, done, used, sub, full, ?_, ?_, by simpa using bound,
    cost.trans (Nat.mul_le_mul_left _ ok.card_used_le)⟩
  · exact fine.pure.trans ((Nat.mul_le_mul_left _ pm).trans (le_of_eq (by ring)))
  · exact fine.mixed.trans ((Nat.mul_le_mul_left _ pm).trans (le_of_eq (by ring)))

end ModularGame.Energy
