import ModularGame.Batch
import ModularGame.Window

/-!
# A block of successive scans

The inductive trace records the evolving matching and candidate lists.
Its three natural-number annotations are insertions, batches, and path work.
-/
open Finset
noncomputable section
namespace ModularGame
variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]
  {m k : ℕ} {x : I → G} {w : Window x m k}

def Active (k : ℕ) (P : Finset G) := 2 ≤ P.card ∧ k ≤ 2 * P.card

inductive Rounds (w : Window x m k) :
    Matching I G → Finset I → Finset G → Matching I G → ℕ → ℕ → ℕ → Prop
  | stop {M : Matching I G} {C : Finset I} {P : Finset G}
      (done : ¬Active k P) : Rounds w M C P M 0 0 0
  | step {M N : Matching I G} {C : Finset I} {P : Finset G} {B : Finset (Triple I G)}
      {d b c : ℕ}
      (active : Active k P) (scan : Scan (w.accept C P) C P B)
      (rest : Rounds w (Matching.runBatch x (w.axis C P) M B.toList)
        (C \ indices B) (P \ slots B) N d b c) :
      Rounds w M C P N (B.card + d) (1 + b) (M.batchWork x (w.axis C P) B + c)

/-- A scan of an active block always makes strict progress. -/
theorem rounds_exist (M : Matching I G) {C : Finset I} {P : Finset G}
    (fit : w.Fits C P) (pm : 0 < m) (pk : 0 < k) (pc : P.card ≤ C.card)
    (ck : C.card ≤ k) :
    ∃ N d b c, Rounds w M C P N d b c := by
  by_cases active : Active k P
  · obtain ⟨B, scan⟩ := scan_exists (w.accept C P) C P
    have progress := fit.batch_lower pk pc ck active.1 active.2 scan
    have pos : 0 < B.card := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at progress
      exact (Nat.not_le_of_lt (Nat.mul_pos pk pm)) progress
    obtain ⟨left, right⟩ := scan.sizes
    have next : w.Fits (C \ indices B) (P \ slots B) := fit.mono sdiff_subset sdiff_subset
    obtain ⟨N, d, b, c, run⟩ :=
      rounds_exist (Matching.runBatch x (w.axis C P) M B.toList)
        next pm pk (by omega) (by omega)
    exact ⟨_, _, _, _, .step active scan run⟩
  · exact ⟨_, _, _, _, .stop active⟩
termination_by P.card
decreasing_by omega

variable {M N : Matching I G} {C : Finset I} {P : Finset G} {d b c : ℕ}

/-- The two inequalities sandwich the number of inserted labels between
k/4 and k/2 when the initial window has k holes. -/
theorem Rounds.progress (r : Rounds w M C P N d b c) (two : 2 ≤ k) :
    2*d ≤ P.card ∧ 2*P.card ≤ k + 4*d := by
  induction r with
  | stop done => unfold Active at done; omega
  | step _ scan _ ih =>
    have := scan.sizes
    omega

theorem Rounds.batches (r : Rounds w M C P N d b c)
    (fit : w.Fits C P) (pk : 0 < k) (pc : P.card ≤ C.card) (ck : C.card ≤ k) :
    b * (k*m) ≤ 1920 * Fintype.card G * d := by
  induction r with
  | stop => simp
  | @step M N C P B d b c active scan _ ih =>
    have prog := fit.batch_lower pk pc ck active.1 active.2 scan
    obtain ⟨left, right⟩ := scan.sizes
    have next : w.Fits (C \ indices B) (P \ slots B) := fit.mono sdiff_subset sdiff_subset
    specialize ih next (by omega) (by omega)
    rw [add_mul, one_mul, mul_add]
    exact Nat.add_le_add prog ih

variable [Fintype I]

/-- Every trace consists of valid individual insertions, even after ignoring
the new holes created by each scan. -/
theorem Rounds.sound (r : Rounds w M C P N d b c)
    (ok : M.Valid x) (hc : C ⊆ M.pending) (hp : P ⊆ M.holes) :
    Matching.Exec x M N c ∧ N.pending.card + d = M.pending.card ∧ c ≤ b * Fintype.card G := by
  induction r with
  | stop => exact ⟨.nil _, rfl, Nat.zero_le _⟩
  | @step M N C P B d b c _ scan _ ih =>
    obtain ⟨e, work, pend, hc', hp'⟩ := scan.execute ok (w.same C P) hc hp
    obtain ⟨f, pend', cost⟩ := ih (e.valid ok) hc' hp'
    refine ⟨e.trans f, by omega, ?_⟩
    rw [add_mul, one_mul]
    exact Nat.add_le_add (work.trans ok.card_used_le) cost

end ModularGame
