import ModularGame.Harmonic

/-!
# Accounting for a single successful batch

Only occurrences that were unused before the step and used afterwards
are debited. An old occurrence that becomes unused is never credited
back. The two harmonic bounds account for fresh labels and for the
number of successful batches separately.
-/
open Finset
noncomputable section
namespace ModularGame.Few

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D : Finset G} {M Q : Matching I G} {x : I → G} {S A : Finset I}
  {L u w j m : ℕ}

def Account (A S : Finset I) (u w m : ℕ) :=
  (A.card:ℝ) + credit (4*u*w^10) m ≤ S.card + (budget u w : ℝ)

omit [DecidableEq I] in
theorem Account.spent (h : Account A S u w m) :
    A.card ≤ S.card + budget u w := by
  have le : (A.card:ℝ) ≤ S.card + (budget u w : ℝ) :=
    (le_add_of_nonneg_right (credit_nonneg _ _)).trans h
  exact_mod_cast le

omit [DecidableEq I] in
theorem start_account (A : Finset I) (wp : 0 < w) (big : u ≤ 2^w) :
    Account A A u w u := add_le_add le_rfl (budget_bound wp big)

namespace Outcome

theorem delta (out : Outcome M Q x D S L u w j) (ok : M.Valid x) :
    Q.holes.card + j = M.holes.card := by
  have le := out.1.card_used_le
  have count := out.2.1
  rw [out.1.card_holes,ok.card_holes]
  omega

theorem decrease (out : Outcome M Q x D S L u w j)
    (ok : M.Valid x) (stage : Stage (Fintype.card G) L u M.holes.card) :
    L ≤ Q.holes.card ∧ Q.holes.card < M.holes.card := by
  obtain ⟨le,gain,_⟩ := out.2.2.2
  have jp : 0 < j := Nat.pos_of_mul_pos_left (stage.mp.trans_le gain)
  have size := out.delta ok
  have cap := stage.cap_bounds.2
  have active := stage.active
  omega

theorem usage (out : Outcome M Q x D S L u w j)
    (stage : Stage (Fintype.card G) L u M.holes.card)
    (wp : 0 < w) (large : L ≤ D.card) :
    (Q.used \ M.used).card * M.holes.card ≤ (4*u*w^10)*j := by
  have amount := out.2.2.2.2.2
  split at amount
  next small =>
    have a := Nat.mul_le_mul_right M.holes.card amount
    have b := Nat.mul_le_mul_right (w^10*j) (stage.copy_rate large small)
    linarith
  next =>
    have size : (Q.used \ M.used).card = j := by
      rw [card_sdiff_of_subset amount.1,out.2.1]
      omega
    rw [size]
    have a := Nat.mul_le_mul_right j stage.initial
    have b : 1*(u*j) ≤ w^10*(u*j) := Nat.mul_le_mul_right _ (pow_pos wp 10)
    have nn := Nat.zero_le (u*w^10*j)
    linarith

theorem debit (out : Outcome M Q x D S L u w j) (dis : Disjoint M.used S) :
    (S \ Q.used).card + (Q.used \ M.used).card = S.card := by
  have same : S ∩ Q.used = Q.used \ M.used := by
    ext i
    constructor
    · intro hi
      obtain ⟨hs,hq⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨hq,fun hm => disjoint_left.mp dis hm hs⟩
    · intro hi
      exact mem_inter.mpr ⟨(out.2.2.1 _ hi).1,(mem_sdiff.mp hi).1⟩
  rw [← same,card_sdiff_add_card_inter]

theorem account (out : Outcome M Q x D S L u w j) (ok : M.Valid x)
    (stage : Stage (Fintype.card G) L u M.holes.card)
    (wp : 0 < w) (large : L ≤ D.card) (dis : Disjoint M.used S)
    (h : Account A S u w M.holes.card) :
    Account A (S \ Q.used) u w Q.holes.card := by
  have payed := pay stage.mp (out.delta ok) (out.usage stage wp large)
  have size : ((S \ Q.used).card:ℝ) + (Q.used \ M.used).card = S.card := by
    exact_mod_cast out.debit dis
  unfold Account at *
  linarith

theorem step (out : Outcome M Q x D S L u w j) (ok : M.Valid x)
    (pos : 0 < M.holes.card) :
    1 + credit (factor w * L) Q.holes.card ≤ credit (factor w * L) M.holes.card := by
  have le : 1 * M.holes.card ≤ factor w * L * j := by rw [one_mul]; exact out.2.2.2.2.1
  simpa only [Nat.cast_one] using pay pos (out.delta ok) le

end Outcome
end ModularGame.Few
