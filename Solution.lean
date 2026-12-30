module

public import ModularGame.Counting
public import ModularGame.Tail

public section

open Finset
noncomputable section
namespace ModularGame
variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [DecidableEq I] [Fintype I]

/-- Every legal insertion preserves both injections. Its charged length
is the number of successful predecessor steps, and the final source u
is exactly the hole returned by the backward search. -/
theorem insertion_certificate (x : I → G) (M : Matching I G) (i : I) (p : G × G)
    (ok : M.Valid x) (hi : i ∈ M.pending) (hp : p ∈ M.holes.offDiag) :
    let N := M.draw x i p
    N.Valid x ∧ N.used = insert i M.used ∧
    ∃ L u, M.Trace x (x i + p.1 + p.2) p.1 L u ∧ L.length = M.toll x i p ∧
      N.holes = insert u ((M.holes.erase p.1).erase p.2) := by
  intro N
  obtain ⟨hs,ht,hne⟩ := Finset.mem_offDiag.mp hp
  have fs := Matching.mem_holes.mp hs
  have ft := Matching.mem_holes.mp ht
  have unused := Matching.mem_pending.mp hi
  obtain ⟨L,u,trace⟩ := Matching.trace_exists ok fs (x i + p.1 + p.2)
  exact ⟨Matching.extend_valid ok fs ft hne unused rfl, rfl, L, u, trace,
    trace.length_eq ok fs, trace.holes_eq ok fs ft hne unused rfl⟩

/-- At one pending label a zero sum forces the final slot. -/
theorem forced_completion (x : I → G) (M : Matching I G) (i : I)
    (card : Fintype.card I = Fintype.card G) (ok : M.Valid x)
    (last : M.pending = {i}) (zero : ∑ j, x j = 0) :
    ∃ p q : I ≃ G, (∀ j, q j - p j = x j) ∧
      (∀ j ∈ M.used, p j = M.src j ∧ q j = M.dest x j) := by
  exact ok.finish card last zero

/-- Uniform ordered pairs cost at most 2 n √n successful lookups in
expectation. The probability of spending more than 5 n √n is at most
exp (−√n). At each step the choice of a new label may use the previous
outcomes. These cost statements also apply to infeasible inputs, since
the process stops just before assigning the final occurrence. -/
theorem random_insertion_work (x : I → G) (card : Fintype.card I = Fintype.card G) :
    let E := Matching.empty I G
    let n := Fintype.card G
    (∃ z, E.Plan x z) ∧ (∀ z, E.Plan x z → z ≤ 2 * (n:ℝ) * √(n:ℝ)) ∧
    (∃ z, E.Average x (Matching.tailIndicator n) z) ∧
    ∀ z, E.Average x (Matching.tailIndicator n) z → z ≤ Real.exp (-√(n:ℝ)) := by
  intro E n
  have pos : 0 < E.pending.card := by
    rw [Matching.empty_pending, card_univ, card]
    exact Fintype.card_pos
  have ok := Matching.empty_valid x
  exact ⟨Matching.plan_exists ok card pos, fun z plan => plan.expected_two ok card,
    Matching.average_exists ok card pos _, fun z avg => avg.tail ok card⟩

omit [DecidableEq G] [DecidableEq I] in
/-- The classical existence criterion of Marshall Hall Jr. -/
theorem ordered_sums (x : I → G) (card : Fintype.card I = Fintype.card G) :
    (∃ a b : I ≃ G, ∀ i, x i = a i + b i) ↔ ∑ i, x i = 0 := by
  exact hall card x

end ModularGame

