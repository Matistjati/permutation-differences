import ModularGame.Tail

/-!
# The ordered-pair rule on a prescribed sequence of indices

The chronological list specifies all but the last occurrence. The
last placement is forced and contributes no old arcs. Both the mean
and the tail below use the same order and the same transition rule.
-/

open Finset
noncomputable section
namespace ModularGame.FixedOrder
open Matching

variable {I G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I]

/-- Expected number of old arcs traversed, adding each path length to
the expected continuation from the resulting matching. -/
def cost (x : I → G) : List I → Matching I G → ℝ
  | [], _ => 0
  | i::L, M =>
    (∑ p ∈ M.holes.offDiag, ((M.toll x i p : ℝ) + cost x L (M.draw x i p))) /
      M.holes.offDiag.card

/-- Expected value of a test function of the total traversal length. -/
def pay (x : I → G) : List I → Matching I G → (ℕ → ℝ) → ℝ
  | [], _, f => f 0
  | i::L, M, f =>
    (∑ p ∈ M.holes.offDiag, pay x L (M.draw x i p) (fun k => f (M.toll x i p + k))) /
      M.holes.offDiag.card

/-- The recursions use legal ordered pairs at every node for any list
of distinct pending indices leaving one occurrence for completion. -/
theorem tree {M : Matching I G} {x : I → G} (size : Fintype.card I = Fintype.card G)
    (ok : M.Valid x) (L : List I) (nd : L.Nodup) (len : L.length + 1 = M.pending.card)
    (sub : ∀ i ∈ L, i ∈ M.pending) (f : ℕ → ℝ) :
    M.Plan x (cost x L M) ∧ M.Average x f (pay x L M f) := by
  induction L generalizing M f with
  | nil => exact ⟨.leaf len.symm, .leaf len.symm f⟩
  | cons i L ih =>
    have two : 1 < M.holes.card := by
      rw [← ok.pending_holes size, ← len, List.length_cons]
      omega
    have hi := sub i (by simp)
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have next (p : G × G) (hp : p ∈ M.holes.offDiag) :=
      ih ((draw_exec ok (mem_pending.mp hi) hp).valid ok) nd
        (by rw [draw, pending_extend, card_erase_of_mem hi, ← len, List.length_cons,
                Nat.add_sub_cancel])
        (by
          intro j hj
          rw [draw, pending_extend, mem_erase]
          exact ⟨by rintro rfl; contradiction, sub j (by simp [hj])⟩)
        (fun k => f (M.toll x i p + k))
    rw [cost, pay]
    exact ⟨.node two hi (fun p hp => (next p hp).1), .node two hi (fun p hp => (next p hp).2)⟩

/-- From the empty matching the prescribed order has mean traversal
cost at most 2n√n and probability at most exp(−√n) of exceeding 5n√n.
The sum condition is only needed for the final witness. -/
theorem bounds (size : Fintype.card I = Fintype.card G) (x : I → G)
    (L : List I) (nd : L.Nodup) (len : L.length + 1 = Fintype.card G) :
    let M := Matching.empty I G
    let n := Fintype.card G
    cost x L M ≤ 2 * (n:ℝ) * √(n:ℝ) ∧
    pay x L M (tailIndicator n) ≤ Real.exp (-√(n:ℝ)) := by
  intro M n
  have ok := Matching.empty_valid x
  obtain ⟨mean,tail⟩ := tree size ok L nd (by rw [empty_pending, card_univ, size, len])
    (by intro i _; rw [empty_pending]; exact mem_univ _) (tailIndicator n)
  exact ⟨mean.expected_two ok size, tail.tail ok size⟩

end ModularGame.FixedOrder
