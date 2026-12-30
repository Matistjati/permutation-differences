import ModularGame.OwnerBound

/-!
# Collection and geometric continuation with generator lists

The input hypotheses use the sizes and overlap bounds of two pools
and deletion robustness of the intact generator entries. The fixed
matrix comparison is discharged before the random experiment.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth
open Many Many.State

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {X Y U V : Finset G} {x : I → G} {M : Matching I G}
  {d H k Δ δ s T w : ℕ} {R J : ℝ} {μ : G → ℝ}

theorem generator_row (q : Flow.Kernel s μ) (rob : Robust μ d H w)
    (xp : 0 < X.card) (yp : 0 < Y.card) (sparse : Sparse Y Δ)
    (fit : Scale X Y Δ d R) (rp : 1 ≤ R)
    (wp : 0 < w) (dp : 0 < d) (lo : d ≤ H) (hi : H ≤ 2^w)
    (jp : 0 ≤ J) (large : (w:ℝ)^2*H^2 ≤ J*d^2) :
    RowBound (control (jump μ) J) X Y (41474*R/(H:ℝ)) :=
  fun _ sep => generator q rob (initial_subprob xp yp _)
    (initial_energy xp yp sep sparse fit) rp wp dp lo hi jp large

theorem generator_probability [DecidableEq I] {E : Finset I}
    (ep : 0 < E.card) (vp : 4 ≤ V.card)
    (spread : Sparse V δ) (seed : 4*d*δ ≤ V.card^2)
    (short : E.card ≤ 2*w*(T+1)) (lists : Few.Robust x E H T)
    (xp : 0 < X.card) (yp : 0 < Y.card) (sparse : Sparse Y Δ)
    (fit : Scale X Y Δ d R) (rp : 1 ≤ R)
    (wp : 0 < w) (dp : 0 < d) (lo : d ≤ H) (hi : H ≤ 2^w)
    (jp : 0 ≤ J) (large : (w:ℝ)^2*H^2 ≤ J*d^2)
    (ok : M.Valid x) (sub : U ⊆ M.holes) (protect : 4*U.card ≤ M.holes.card)
    (kp : 0 < k) (small : 40*k ≤ M.holes.card) :
    forecast x U (failure x X Y (mixture x E V) J k Δ (41474*R/(H:ℝ))) k (init M) ≤ 3/5 := by
  have q := mixture_kernel x ep (by omega : 0 < V.card)
  have rob := mixture_robust ep vp spread seed wp short lists
  have rows := generator_row q rob xp yp sparse fit rp wp dp lo hi jp large
  have := dp.trans_le lo
  have := zero_lt_one.trans_le rp
  exact probability q jp (by positivity) rows ok sub protect xp yp kp small sparse

end ModularGame.Smooth
