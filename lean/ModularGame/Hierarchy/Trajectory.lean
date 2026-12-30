import ModularGame.Hierarchy.Partition

/-!
# Trajectories from the entire group and their target visits

Every transition is a permutation while the list of deficient
labels is fixed. A time and a target head determine a unique
trajectory, recovered by the inverse transition at each step.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

variable {G : Type*} [AddCommGroup G]
  {σ : Equiv.Perm G} {x : ℕ → G} {D k i : ℕ} {s : G}

def move (σ : Equiv.Perm G) (a : G) := (Equiv.addRight a).trans σ.symm

def advance (σ : Equiv.Perm G) (x : ℕ → G) (D : ℕ) : ℕ → Equiv.Perm G
  | 0 => Equiv.refl G
  | i+1 => if i < D then (advance σ x D i).trans (move σ (x i)) else advance σ x D i

def trajectory (σ : Equiv.Perm G) (x : ℕ → G) (D : ℕ) (s : G) (i : ℕ) :=
  advance σ x D i s

theorem traversal (σ : Equiv.Perm G) (x : ℕ → G) (s : G) (hi : i < D) :
    let p := trajectory σ x D s
    p i + x i = σ (head p i) := by
  simp [trajectory,advance,head,hi,move]

theorem backward (σ : Equiv.Perm G) (x : ℕ → G) (s : G) (hi : i < D) :
    let p := trajectory σ x D s
    p i = σ (head p i) - x i := eq_sub_iff_add_eq.mpr (traversal σ x s hi)

theorem padded_trajectory (σ : Equiv.Perm G) (x : ℕ → G) (D : ℕ) (s : G) :
    ∀ i ≥ D, trajectory σ x D s (i+1) = trajectory σ x D s i := by
  intro i hi
  simp [trajectory,advance,not_lt.mpr hi]

def origin (σ : Equiv.Perm G) (x : ℕ → G) (D i : ℕ) (v : G) :=
  (advance σ x D (i+1)).symm v

theorem recover (σ : Equiv.Perm G) (x : ℕ → G) (D i : ℕ) (v : G) :
    head (trajectory σ x D (origin σ x D i v)) i = v :=
  Equiv.apply_symm_apply _ _

theorem unique_origin (σ : Equiv.Perm G) (x : ℕ → G) (D i : ℕ) (s : G) :
    origin σ x D i (head (trajectory σ x D s) i) = s :=
  Equiv.symm_apply_apply _ _

variable [DecidableEq G] [Fintype G]

def visit (A : Finset G) (p : ℕ → G) (i : ℕ) : ℕ := if head p i ∈ A then 1 else 0

theorem visit_total (σ : Equiv.Perm G) (x : ℕ → G) (D : ℕ) (A : Finset G) :
    ∑ s, weight (visit A (trajectory σ x D s)) (range D) = D*A.card := by
  have line (i : ℕ) (_ : i ∈ range D) :
      ∑ s, visit A (trajectory σ x D s) i = A.card := by
    change (∑ s, if advance σ x D (i+1) s ∈ A then (1:ℕ) else 0) = A.card
    rw [Equiv.sum_comp (advance σ x D (i+1)) (fun v => if v ∈ A then (1:ℕ) else 0)]
    simp
  unfold weight
  rw [sum_comm,sum_congr rfl line,sum_const,card_range,smul_eq_mul]

def Forest (σ : Equiv.Perm G) (x : ℕ → G) (D k : ℕ) (t : G → Tree) :=
  ∀ s, Build D (trajectory σ x D s) 0 k (t s)

theorem forest_exists (σ : Equiv.Perm G) (x : ℕ → G) (D k : ℕ) :
    ∃ t, Forest σ x D k t := by
  choose t proof using fun s => build (padded_trajectory σ x D s) 0 k
  exact ⟨t,proof⟩

end ModularGame.Hierarchy
