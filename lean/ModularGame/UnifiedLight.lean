import ModularGame.OwnerBound
import ModularGame.LightSmoothing

/-!
# Collection and continuation for a light reference law

The hypothesis Close controls every character before the collection.
Both the continuation permutation and the final appended transition
may depend on the resulting state.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth
open Many Many.State

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {X Y U : Finset G} {x : I → G} {M : Matching I G}
  {H k Δ s : ℕ} {a b J : ℝ} {μ ρ : G → ℝ}

theorem light_row (q : Flow.Kernel s μ) (ref : Flow.Kernel H ρ)
    (close : Close μ ρ a) (ap : 0 ≤ a) (jp : 0 < J)
    (xp : 0 < X.card) (yp : 0 < Y.card) (sparse : Sparse Y Δ)
    (fit : Scale X Y Δ 1 b) :
    RowBound (control (jump μ) J) X Y ((2/J + 2*a)*b + 2/H) := by
  intro R sep
  exact light q ref close ap jp (initial_subprob xp yp R)
    (by simpa using initial_energy xp yp sep sparse fit)

theorem light_probability (q : Flow.Kernel s μ) (ref : Flow.Kernel H ρ)
    (close : Close μ ρ a) (ap : 0 ≤ a) (jp : 0 < J) (bp : 0 ≤ b)
    (xp : 0 < X.card) (yp : 0 < Y.card) (sparse : Sparse Y Δ)
    (fit : Scale X Y Δ 1 b)
    (ok : M.Valid x) (sub : U ⊆ M.holes) (protect : 4*U.card ≤ M.holes.card)
    (kp : 0 < k) (small : 40*k ≤ M.holes.card) :
    forecast x U (failure x X Y μ J k Δ ((2/J + 2*a)*b + 2/H)) k (init M) ≤ 3/5 := by
  have rows := light_row q ref close ap jp xp yp sparse fit
  have := ref.pos
  exact probability q jp.le (by positivity) rows ok sub protect xp yp kp small sparse

end ModularGame.Smooth
