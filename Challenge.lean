module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Permutation sums and random reflection insertion

An occurrence i has source pᵢ and destination qᵢ = pᵢ + xᵢ.
Each internal node chooses the next unused occurrence before drawing
a uniformly random ordered pair (s,t) of distinct unused sources.
The reflection parameter is h = xᵢ + s + t. We reverse the path ending
at s and give the new occurrence source t. A step costs the number of
old arcs traversed. The final forced slot has cost zero.

This is the statement-only file. Each theorem here has a placeholder
by design. Comparator checks the proofs in the separate Solution module.
-/

open Finset
noncomputable section
namespace ModularGame

/-- A quantitative form of the ordered two-permutation criterion.
The result is stated using only standard types and natural arithmetic. -/
theorem witness_count {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G]
    (card : Fintype.card I = Fintype.card G) (two : 1 < Fintype.card G)
    (x : I → G) (zero : ∑ i, x i = 0) :
    (Fintype.card G).factorial * (Fintype.card G - 1).factorial ≤
      Nat.card {p : (I ≃ G) × (I ≃ G) // ∀ i, x i = p.1 i + p.2 i} *
        (Fintype.card G - 1)^(Fintype.card G - 1) := by
  sorry


structure Matching (I G : Type*) where
  used : Finset I
  src : I → G

namespace Matching
variable {I G : Type*} [AddCommGroup G]

def dest (M : Matching I G) (x : I → G) (i : I) := M.src i + x i

structure Valid (M : Matching I G) (x : I → G) : Prop where
  left : Set.InjOn M.src ↑M.used
  right : Set.InjOn (M.dest x) ↑M.used

def Free (M : Matching I G) (s : G) := ∀ i ∈ M.used, M.src i ≠ s

def head (M : Matching I G) (x : I → G) (h : G) (i : I) := h - M.dest x i

/-- An oriented walk from vertex v to the fixed sink s, with an explicit length. -/
inductive Walk (M : Matching I G) (x : I → G) (h s : G) : G → ℕ → Prop
  | stop : Walk M x h s s 0
  | step {i : I} (hi : i ∈ M.used) {n : ℕ} (rest : Walk M x h s (M.head x h i) n) :
      Walk M x h s (M.src i) (n+1)

def Reaches (M : Matching I G) (x : I → G) (h s v : G) := ∃ n, M.Walk x h s v n

open scoped Classical
def path (M : Matching I G) (x : I → G) (h s : G) : Finset I :=
  M.used.filter fun i => M.Reaches x h s (M.src i)

/-- The path reversal (prior to adding a new occurrence). -/
def flip (M : Matching I G) (x : I → G) (h s : G) : Matching I G :=
  ⟨M.used, fun i => if M.Reaches x h s (M.src i) then M.head x h i else M.src i⟩

/-- Follow predecessors until there is no incoming arc. -/
inductive Trace (M : Matching I G) (x : I → G) (h : G) : G → List I → G → Prop
  | done {u : G} (stop : ∀ i ∈ M.used, M.head x h i ≠ u) : Trace M x h u [] u
  | step {i : I} (hi : i ∈ M.used) {L : List I} {u : G}
      (tail : Trace M x h (M.src i) L u) :
      Trace M x h (M.head x h i) (i :: L) u

def empty (I G : Type*) [Zero G] : Matching I G := ⟨∅, fun _ => 0⟩

def toll (M : Matching I G) (x : I → G) (i : I) (p : G × G) : ℕ :=
  (M.path x (x i + p.1 + p.2) p.1).card

variable [Fintype G] [DecidableEq G] [DecidableEq I]

/-- Reverse at s, then insert the arc t → s with label x i. -/
def extend (M : Matching I G) (x : I → G) (h s t : G) (i : I) : Matching I G :=
  ⟨insert i M.used, Function.update (M.flip x h s).src i t⟩

def draw (M : Matching I G) (x : I → G) (i : I) (p : G × G) : Matching I G :=
  M.extend x (x i + p.1 + p.2) p.1 p.2 i

variable [Fintype I]

def holes (M : Matching I G) : Finset G := (M.used.image M.src)ᶜ
def pending (M : Matching I G) : Finset I := M.usedᶜ

/-- Every internal node chooses a pending occurrence and samples a uniform
ordered pair of distinct holes. Its real annotation is the finite average
of the immediate work plus each child's annotation. Leaves have one label
left, to be paired with the unique unused source and destination. -/
inductive Plan (x : I → G) : Matching I G → ℝ → Prop
  | leaf {M : Matching I G} (one : M.pending.card = 1) : Plan x M 0
  | node {M : Matching I G} {i : I} (two : 1 < M.holes.card) (hi : i ∈ M.pending)
      {c : G × G → ℝ}
      (children : ∀ p ∈ M.holes.offDiag, Plan x (M.draw x i p) (c p)) :
      Plan x M ((∑ p ∈ M.holes.offDiag, ((M.toll x i p : ℝ) + c p)) /
        M.holes.offDiag.card)

/-- Finite average of a terminal payoff depending on the total work. -/
inductive Average (x : I → G) : Matching I G → (ℕ → ℝ) → ℝ → Prop
  | leaf {M : Matching I G} (one : M.pending.card = 1) (f : ℕ → ℝ) :
      Average x M f (f 0)
  | node {M : Matching I G} {i : I} {f : ℕ → ℝ} (two : 1 < M.holes.card)
      (hi : i ∈ M.pending) {c : G × G → ℝ}
      (children : ∀ p ∈ M.holes.offDiag,
        Average x (M.draw x i p) (fun k => f (M.toll x i p + k)) (c p)) :
      Average x M f ((∑ p ∈ M.holes.offDiag, c p) / M.holes.offDiag.card)

def tailIndicator (n k : ℕ) : ℝ := if 5 * (n:ℝ) * √(n:ℝ) < k then 1 else 0

end Matching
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
  sorry

/-- At one pending label a zero sum forces the final slot. -/
theorem forced_completion (x : I → G) (M : Matching I G) (i : I)
    (card : Fintype.card I = Fintype.card G) (ok : M.Valid x)
    (last : M.pending = {i}) (zero : ∑ j, x j = 0) :
    ∃ p q : I ≃ G, (∀ j, q j - p j = x j) ∧
      (∀ j ∈ M.used, p j = M.src j ∧ q j = M.dest x j) := by
  sorry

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
  sorry

omit [DecidableEq G] [DecidableEq I] in
/-- The classical existence criterion of Marshall Hall Jr. -/
theorem ordered_sums (x : I → G) (card : Fintype.card I = Fintype.card G) :
    (∃ a b : I ≃ G, ∀ i, x i = a i + b i) ↔ ∑ i, x i = 0 := by
  sorry

end ModularGame
