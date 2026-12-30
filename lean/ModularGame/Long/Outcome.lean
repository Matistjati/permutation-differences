import ModularGame.Long.Progress

/-!
# Single-trial interface for adaptive scheduling

Preparation consists of exactly the specified number of flips at
uniformly sampled events. The progress certificate refers to the
prepared matching so the identity of its old slots is preserved.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Matching

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M N : Matching I G} {x : I → G} {j : ℕ}

inductive Shuffled (x : I → G) : Matching I G → ℕ → Matching I G → Prop
  | done (M : Matching I G) : Shuffled x M 0 M
  | step {M N : Matching I G} {j : ℕ} {e : G × G} (mem : e ∈ Mixing.events M)
      (later : Shuffled x (Mixing.swap M x e) j N) : Shuffled x M (j+1) N

theorem Shuffled.same (s : Shuffled x M j N) : N.used = M.used := by
  induction s with
  | done => rfl
  | step _ _ ih => exact ih

theorem Shuffled.valid (s : Shuffled x M j N) (ok : M.Valid x) : N.Valid x := by
  induction s with
  | done => exact ok
  | step h _ ih => exact ih (Mixing.swap_valid ok h)

theorem Shuffled.holes (s : Shuffled x M j N) (ok : M.Valid x) : N.holes.card = M.holes.card := by
  rw [(s.valid ok).card_holes,s.same,ok.card_holes]

variable [DecidableEq I]

def Outcome (M : Matching I G) (x : I → G) (w ℓ D : ℕ) (pay : Finset I → Prop)
    (N : Matching I G) :=
  ∃ P, Shuffled x M (Few.steps M.holes.card w) P ∧ P.Valid x ∧ P.used = M.used ∧
    P.holes.card = M.holes.card ∧ Progress P x ℓ D pay N

end ModularGame.Long
