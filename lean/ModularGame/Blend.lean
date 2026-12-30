import ModularGame.Blend.Attach
import ModularGame.Assembly

/-!
# Discharging the small-support contract

Cost units count linear scans and the fourth powers of dimensions at
nodes of the merge tree. As in the other fast schedule traces, factors
polylogarithmic in the group size are outside this model.
-/
open Finset
noncomputable section
namespace ModularGame.Blend

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype I] [Fintype G]
  [DecidableEq I] {x : I → G} {L : ℕ}

inductive Build (x : I → G) : Finset I → Matching I G → ℕ → Prop
  | empty : Build x ∅ (Matching.empty I G) 0
  | combine {A : Finset I} {M : Matching I G} {σ : Equiv.Perm G} {z : ℕ}
      (tree : Tree (freq A x) (A.image x) σ z)
      (used : M.used = keep A x (color σ))
      (assigned : ∀ i ∈ M.used, M.dest x i = σ (M.src i)) :
      Build x A M (z + Fintype.card G)

omit [DecidableEq I] in
/-- Every nonempty construction admits a tableau trace at the
group-size precision, even on a sublist of a larger index set. -/
theorem Build.bounded {A : Finset I} {M : Matching I G} {z : ℕ}
    (run : Build x A M z) (size : A.card ≤ Fintype.card G) (pos : A.Nonempty) :
    ∃ (σ : Equiv.Perm G) (t : ℕ),
      BoundedTree (freq A x) (depth (Fintype.card G)+1) (A.image x) σ t ∧
      M.used = keep A x (color σ) ∧ (∀ i ∈ M.used, M.dest x i = σ (M.src i)) ∧
      z = t + Fintype.card G := by
  cases run with
  | empty => exact (not_nonempty_empty pos).elim
  | combine tree used assigned =>
    refine ⟨_,_,tree.precision ?_,used,assigned,rfl⟩
    rwa [freq_support]

def cost (n L : ℕ) := 2*n*L + 2*L^4

def maximumMissed (n L : ℕ) := 30*L*depth n

theorem build (card : Fintype.card I = Fintype.card G)
    (x : I → G) (A : Finset I) (few : (A.image x).card < L) :
    ∃ (M : Matching I G) (z : ℕ), Build x A M z ∧ M.Valid x ∧ M.used ⊆ A ∧
      (A \ M.used).card ≤ maximumMissed (Fintype.card G) L ∧ z ≤ cost (Fintype.card G) L := by
  by_cases h : A = ∅
  · subst A
    exact ⟨_, _, .empty, Matching.empty_valid x, Subset.rfl, by simp, Nat.zero_le _⟩
  have pos := card_pos.mpr ((nonempty_iff_ne_empty.mpr h).image x)
  obtain ⟨σ,z,e,tree,err⟩ :=
    approximate (freq A x) pos (fun _ ha => freq_pos.mpr ha)
  obtain ⟨M,ok,used,assigned⟩ := attach A x σ
  refine ⟨M,_,.combine tree used assigned,ok,?_,?_,?_⟩
  · rw [used]
    exact filter_subset _ _
  · rw [used]
    exact (err.missed card).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few.le))
  · exact tree.cost.trans (Nat.add_le_add (Nat.mul_le_mul_left _ few.le)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left few.le _)))

def blender (card : Fintype.card I = Fintype.card G) (x : I → G) (L : ℕ) :
    Blender x L where
  trace := Build x
  cost := cost (Fintype.card G) L
  missed := maximumMissed (Fintype.card G) L
  build := build card x

end ModularGame.Blend
