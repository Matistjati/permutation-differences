module

public import ModularGame.Completion
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Executions and a packing inequality for paths

A unit of path work is one successful predecessor lookup. Each insertion has
one further, unsuccessful lookup. This is separate from finding a schedule.
-/
open Finset
noncomputable section
namespace ModularGame
variable {I G : Type*} [AddCommGroup G]
namespace Matching
variable {M : Matching I G} {x : I → G} {h : G}

/-- A common reflection and different holes give disjoint paths. -/
theorem sum_path_le {B : Type*} (ok : M.Valid x) (h : G)
    (S : Finset B) (v : B → G) (free : ∀ b ∈ S, M.Free (v b))
    (inj : Set.InjOn v ↑S) :
    ∑ b ∈ S, (M.path x h (v b)).card ≤ M.used.card := by
  classical
  have hd : (↑S : Set B).PairwiseDisjoint (fun b => M.path x h (v b)) := by
    intro b hb c hc ne
    exact path_disjoint ok (free b hb) (free c hc) (fun e => ne (inj hb hc e))
  rw [← card_biUnion hd]
  apply card_le_card
  intro i hi
  obtain ⟨_, _, hi'⟩ := mem_biUnion.mp hi
  exact path_subset hi'

variable [DecidableEq I]

/-- At every step the cost uses an actual backwards search from a hole. -/
inductive Exec (x : I → G) : Matching I G → Matching I G → ℕ → Prop
  | nil (M : Matching I G) : Exec x M M 0
  | step {M N : Matching I G} {i : I} {s t h u : G} {L : List I} {c : ℕ}
      (hi : i ∉ M.used) (hs : M.Free s) (ht : M.Free t) (hst : s ≠ t)
      (hh : h = x i + s + t) (search : M.Trace x h s L u)
      (tail : Exec x (M.extend x h s t i) N c) : Exec x M N (L.length + c)

variable {N P : Matching I G} {c d : ℕ}

theorem Exec.valid (ok : M.Valid x) (e : Exec x M N c) : N.Valid x := by
  induction e with
  | nil => exact ok
  | step hi hs ht hst hh _ _ ih => exact ih (extend_valid ok hs ht hst hi hh)

theorem Exec.subset (e : Exec x M N c) : M.used ⊆ N.used := by
  induction e with
  | nil => exact Subset.rfl
  | step _ _ _ _ _ _ _ ih => exact (subset_insert _ _).trans ih

theorem Exec.trans (e : Exec x M N c) (f : Exec x N P d) : Exec x M P (c + d) := by
  induction e with
  | nil => simpa using f
  | step hi hs ht hst hh q _ ih =>
    rw [add_assoc]
    exact .step hi hs ht hst hh q (ih f)

variable [Fintype G]

theorem Exec.one {s t : G} {i : I} (ok : M.Valid x) (hs : M.Free s) (ht : M.Free t)
    (hst : s ≠ t) (hi : i ∉ M.used) (hh : h = x i + s + t) :
    Exec x M (M.extend x h s t i) (M.path x h s).card := by
  obtain ⟨L, u, q⟩ := trace_exists ok hs h
  have e := Exec.step hi hs ht hst hh q (Exec.nil _)
  rwa [Nat.add_zero, q.length_eq ok hs] at e

theorem Exec.cost_le (ok : M.Valid x) (e : Exec x M N c) :
    c + M.used.card * Fintype.card G ≤ N.used.card * Fintype.card G := by
  classical
  induction e with
  | nil => simp
  | @step M N i s t h u L c hi hs ht hst hh q _ ih =>
    have hp : L.length ≤ Fintype.card G := by
      rw [q.length_eq ok hs]
      exact (card_le_card path_subset).trans ok.card_used_le
    specialize ih (extend_valid ok hs ht hst hi hh)
    rw [extend_used, card_insert_of_notMem hi, Nat.add_mul, one_mul] at ih
    omega

variable [Fintype I]

/-- Stop after assigning all but one label. This also handles the tail of
the deterministic algorithm where arbitrary choices suffice. -/
theorem tail_run {M : Matching I G} (ok : M.Valid x) (card : Fintype.card I = Fintype.card G)
    (pos : 0 < M.pending.card) :
    ∃ N c, Exec x M N c ∧ N.pending.card = 1 ∧ c ≤ M.pending.card * Fintype.card G := by
  classical
  by_cases two : 1 < M.pending.card
  · have le : M.used.card + 1 < Fintype.card G := by
      rw [pending, card_compl, card] at two
      omega
    obtain ⟨s, t, hs, ht, hst⟩ := ok.two_holes le
    obtain ⟨i, hi⟩ := card_pos.mp pos
    have e := Exec.one ok hs ht hst (mem_pending.mp hi) rfl
    have next := e.valid ok
    have shrink : (M.extend x (x i + s + t) s t i).pending.card = M.pending.card - 1 := by
      rw [pending_extend, card_erase_of_mem hi]
    obtain ⟨N, c, f, last, _⟩ := tail_run next card (by rw [shrink]; omega)
    have total := e.trans f
    refine ⟨N, _, total, last, ?_⟩
    have bound := total.cost_le ok
    have hcard : M.pending.card + M.used.card = Fintype.card I := by
      rw [pending, card_compl, Nat.sub_add_cancel (card_le_univ M.used)]
    have hb := Nat.mul_le_mul_right (Fintype.card G) (card_le_univ N.used)
    rw [← hcard, Nat.add_mul] at hb
    omega
  · exact ⟨M, 0, .nil M, by omega, Nat.zero_le _⟩
termination_by M.pending.card
decreasing_by rw [shrink]; omega

end Matching
end ModularGame
