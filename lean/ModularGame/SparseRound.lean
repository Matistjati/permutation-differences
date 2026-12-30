import ModularGame.SparseBatch

/-!
# One round of sparse completion

Start with at least three quarters of the stage's holes and at most
m/16 candidate indices. Prepare once, then use greedy batches until the
number of outstanding candidates has fallen by a factor of two.
-/
open Finset
noncomputable section
namespace ModularGame.Sparse
open Energy

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M N : Matching I G}
  {P A : Finset G} {X Y : Finset I} {x : I → G} {m b : ℕ}

inductive Batches (P : Finset G) (X : Finset I) (x : I → G) (b : ℕ) :
    Matching I G → Finset G → Finset I → Matching I G → Finset I → ℕ → ℕ → Prop
  | stop {M : Matching I G} {A : Finset G} {Y : Finset I}
      (done : 2*Y.card ≤ X.card) : Batches P X x b M A Y M Y 0 0
  | step {M N : Matching I G} {A : Finset G} {Y Z : Finset I} {q c : ℕ}
      {h : G} {B : Finset (Triple I G)}
      (active : X.card < 2*Y.card)
      (best : ∀ z, score P A X Y x (8192*b) z ≤ score P A X Y x (8192*b) h)
      (scan : Scan (good P X x (8192*b) h) Y A B)
      (rest : Batches P X x b (Matching.runBatch x h M B.toList)
        (A \ slots B) (Y \ indices B) N Z q c) :
      Batches P X x b M A Y N Z (1+q) (M.batchWork x h B + c)

theorem batches (scale : Scale m b X x) (wide : 32 ≤ m) (small : 16*X.card ≤ m)
    (cp : P.card = m/2) (pure : pureEnergy P ≤ 104 * b * m^2)
    (mixed : mixedEnergy P X x ≤ 49 * b * m * X.card)
    {M : Matching I G} {A : Finset G} {Y : Finset I}
    (ok : M.Valid x) (ap : A ⊆ P) (yx : Y ⊆ X) (ha : A ⊆ M.holes) (hy : Y ⊆ M.pending)
    (balance : 2*X.card + A.card = P.card + 2*Y.card) :
    ∃ (N : Matching I G) (Z : Finset I) (q c : ℕ),
      Batches P X x b M A Y N Z q c ∧ Matching.Exec x M N c ∧
      Z ⊆ Y ∧ 2*Z.card ≤ X.card ∧ N.pending = (M.pending \ Y) ∪ Z ∧
      q * (X.card * m^2) ≤ 2949120 * Fintype.card G * b * (Y.card - Z.card) ∧
      c ≤ q*Fintype.card G := by
  by_cases done : 2*Y.card ≤ X.card
  · exact ⟨M, Y, 0, 0, .stop done, .nil _, Subset.rfl, done,
      (sdiff_union_of_subset hy).symm, by simp, Nat.zero_le _⟩
  obtain ⟨h, B, best, scan, gain⟩ := extract scale ap yx pure mixed
    (by omega) (by omega) (by omega)
  have pick : 0 < B.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at gain
    exact (Nat.not_le_of_lt (Nat.mul_pos scale.pos (by positivity))) gain
  obtain ⟨ys, slots⟩ := scan.sizes
  have shared := same P X x (8192*b) h
  obtain ⟨exe, paths, _, hy', ha'⟩ := scan.execute ok shared hy ha
  obtain ⟨N, Z, q, c, rest, e, sub, half, pend, count, work⟩ :=
    batches scale wide small cp pure mixed (exe.valid ok) (sdiff_subset.trans ap)
      (sdiff_subset.trans yx) ha' hy' (by omega)
  refine ⟨N, Z, _, _, .step (by omega) best scan rest, exe.trans e, sub.trans sdiff_subset,
    half, ?_, ?_, ?_⟩
  · rw [pend, scan.pending_after ok shared hy ha]
    have eq : (M.pending \ indices B) \ (Y \ indices B) = M.pending \ Y := by
      ext i
      have hsub : i ∈ indices B → i ∈ Y := fun hi => scan.indices_subset hi
      simp only [mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, fun p => h.2 ⟨p,h.1.2⟩⟩,
        fun h => ⟨⟨h.1, fun e => h.2 (hsub e)⟩, fun e => h.2 e.1⟩⟩
    rw [eq]
  · have := card_le_card sub
    rw [show Y.card - Z.card = B.card + ((Y \ indices B).card - Z.card) by omega,
      add_mul, one_mul, mul_add]
    exact Nat.add_le_add gain count
  · rw [add_mul, one_mul]
    exact Nat.add_le_add (paths.trans ok.card_used_le) work
termination_by Y.card
decreasing_by omega

/-- A fixed preparation followed by the batches selected using its
original energy tables. The last three counts record groups, batches,
and the combined number of successful path lookups. -/
inductive Round (m b : ℕ) (X : Finset I) (x : I → G) :
    Matching I G → Matching I G → Finset I → ℕ → ℕ → ℕ → Prop
  | make {M K N : Matching I G} {P : Finset G} {Z : Finset I} {g q c d : ℕ}
      (setup : Preparation m b X x M ∅ K P g c)
      (steps : Batches P X x b K P X N Z q d) :
      Round m b X x M N Z g q (c+d)

theorem round_exists (scale : Scale m b X x) (wide : 32 ≤ m) (small : 16*X.card ≤ m)
    (ok : M.Valid x) (hy : X ⊆ M.pending)
    (many : 3*m ≤ 4*M.holes.card) (few : M.holes.card ≤ m) :
    ∃ (N : Matching I G) (Z : Finset I) (g q c : ℕ),
      Round m b X x M N Z g q c ∧ N.Valid x ∧
      Z ⊆ X ∧ 2*Z.card ≤ X.card ∧ N.pending = (M.pending \ X) ∪ Z ∧
      g*b < m/2+b ∧ q*m^2 ≤ 2949120*Fintype.card G*b ∧ c ≤ (g+q)*Fintype.card G := by
  obtain ⟨K, P, g, c, setup, good, keep, hp, cp, pure, mixed, groups, paths⟩ :=
    prepare scale ok many few
  have pend : K.pending = M.pending := by rw [Matching.pending, Matching.pending, keep]
  obtain ⟨N, Z, q, d, run, exe, sub, half, left, count, work⟩ :=
    batches scale wide small cp pure mixed good Subset.rfl Subset.rfl hp
      (by rw [pend]; exact hy) (by omega)
  refine ⟨N, Z, g, q, _, .make setup run, exe.valid good, sub, half, by rwa [pend] at left,
    groups, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ scale.pos
    calc
      _ = q * (X.card * m^2) := by ring
      _ ≤ _ := count
      _ ≤ 2949120 * Fintype.card G * b * X.card :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  · rw [add_mul]
    exact Nat.add_le_add paths work

end ModularGame.Sparse
