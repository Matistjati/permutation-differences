import ModularGame.Partial.Process

/-!
# Realizing all but R labels of an arbitrary input

We require no condition on the sum. Every terminal matching uses
all but R input indices. All transitions along a route have positive
mass under the corresponding experiment.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Partial
open Support Matching

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M N : Matching I G} {x : I → G} {Z : Finset I}
  {w F L R : ℕ} {c : ℝ} {cost done : ℕ → ℝ}

inductive Route (x : I → G) (Z : Finset I) (w F L R : ℕ) :
    Matching I G → Matching I G → Prop
  | finish {M : Matching I G} (last : M.holes.card = R) : Route x Z w F L R M M
  | first {M N : Matching I G} {i : I} {j : G×G}
      (active : R < M.holes.card) (early : Individual (Fintype.card G) M.holes.card Z.card w)
      (fresh : i ∉ M.used) (pair : j ∈ M.holes.offDiag)
      (child : Route x Z w F L R (M.draw x i j) N) : Route x Z w F L R M N
  | trial {M U N : Matching I G} {p z : ℝ} {K : (Matching I G → ℝ) → ℝ}
      (range : Window (Fintype.card G) M.holes.card Z.card w F L R)
      (stage : Stage x Z M w F R p z K) (positive : 0 < mass K U)
      (child : Route x Z w F L R U N) : Route x Z w F L R M N

theorem Route.result (r : Route x Z w F L R M N)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) (ok : M.Valid x) :
    N.Valid x ∧ N.pending.card = R := by
  induction r with
  | finish last => exact ⟨ok,(ok.pending_holes size).trans last⟩
  | first _ _ fresh pair _ ih => exact ih ((draw_exec ok fresh pair).valid ok)
  | trial range stage pos _ ih => exact ih ((stage.contract size cap range).rule.supported pos).ok

theorem Process.route (run : Process x Z w F L R M c cost done)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) :
    ∃ N, Route x Z w F L R M N := by
  have := finite_matching I G
  induction run with
  | finish last => exact ⟨_,.finish last⟩
  | @first M i _ _ _ active early two fresh _ ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp (pair_count_pos two))
    obtain ⟨N,child⟩ := ih j hj
    exact ⟨N,.first active early fresh hj child⟩
  | trial range stage _ ih =>
    have rule := stage.contract size cap range
    obtain ⟨U,pos,ok⟩ := rule.rule.exists_positive rule.positive
    obtain ⟨N,child⟩ := ih U ok
    exact ⟨N,.trial range stage pos child⟩

def Construction (x : I → G) (Z : Finset I) (w F L R : ℕ) :=
  ∃ (c : ℝ) (cost done : ℕ → ℝ), Process x Z w F L R (Matching.empty I G) c cost done ∧
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
    c * Z.card ≤ budget (Fintype.card G) w L ∧
    ∃ N, Route x Z w F L R (Matching.empty I G) N ∧ N.Valid x ∧ N.pending.card = R

theorem partial_abelian (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F)
    (a : Setting (Fintype.card G) Z.card w F L R) (small : R ≤ Fintype.card G) :
    Construction x Z w F L R := by
  have ok := Matching.empty_valid x
  have eq : (Matching.empty I G).holes.card = Fintype.card G := by
    rw [Matching.empty_holes,card_univ]
  obtain ⟨c,cost,done,run⟩ := process_exists size a ok (by rwa [eq])
  obtain ⟨N,route⟩ := run.route size cap
  have limit := run.tends size cap
  have paid := (le_div_iff₀ (Nat.cast_pos.mpr a.sp)).mp (run.bound size cap a ok)
  rw [eq] at paid
  exact ⟨c,cost,done,run,limit.1,limit.2,paid.trans a.setup,N,route,route.result size cap ok⟩

end ModularGame.Partial
