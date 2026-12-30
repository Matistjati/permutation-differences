import ModularGame.Support.Process
import ModularGame.Support.Distribution

/-!
# The dense-support construction for any finite abelian group

If n is the order of the group, w ≥ 16 and n < 2^w, the limiting
charge times the support size is bounded by 2^74 n² w^5. A route
takes only successors of strictly positive mass.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {w : ℕ}
  {c : ℝ} {cost done : ℕ → ℝ} {a b : I ≃ G}

inductive Route (x : I → G) (w : ℕ) : Matching I G → (I ≃ G) → (I ≃ G) → Prop
  | finish {M : Matching I G} {a b : I ≃ G} {z : ℕ}
      (last : Last (Fintype.card G) M.holes.card (support x) w)
      (complete : Finished M x a b z) : Route x w M a b
  | first {M : Matching I G} {i : I} {j : G×G} {a b : I ≃ G}
      (early : Early (Fintype.card G) M.holes.card (support x) w)
      (fresh : i ∉ M.used) (pair : j ∈ M.holes.offDiag)
      (child : Route x w (M.draw x i j) a b) : Route x w M a b
  | trial {M N : Matching I G} {p z : ℝ} {K : (Matching I G → ℝ) → ℝ} {a b : I ≃ G}
      (range : Dense (Fintype.card G) M.holes.card (support x) w)
      (stage : Stage x M w p z K) (positive : 0 < mass K N)
      (child : Route x w N a b) : Route x w M a b

theorem Route.result (r : Route x w M a b) : ∀ i, x i = a i + b i := by
  induction r with
  | finish _ solved => exact solved.1
  | first _ _ _ _ ih => exact ih
  | trial _ _ _ _ ih => exact ih

theorem Process.route (run : Process x w M c cost done)
    (size : Fintype.card I = Fintype.card G) :
    ∃ a b, Route x w M a b := by
  have := finite_matching I G
  induction run with
  | finish last solved => exact ⟨_,_,.finish last solved⟩
  | @first M i _ _ _ early two fresh _ ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp (Matching.pair_count_pos two))
    obtain ⟨a,b,child⟩ := ih j hj
    exact ⟨a,b,.first early fresh hj child⟩
  | trial range stage _ ih =>
    have rule := stage.contract size range
    obtain ⟨N,pos,ok⟩ := rule.rule.exists_positive rule.positive
    obtain ⟨a,b,child⟩ := ih N ok
    exact ⟨a,b,.trial range stage pos child⟩

def Construction (x : I → G) (w : ℕ) :=
  ∃ (c : ℝ) (cost done : ℕ → ℝ), Process x w (Matching.empty I G) c cost done ∧
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
    c * support x ≤ budget (Fintype.card G) w ∧
    ∃ a b, Route x w (Matching.empty I G) a b ∧ ∀ i, x i = a i + b i

theorem dense_abelian (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) :
    Construction x w := by
  have ok := Matching.empty_valid x
  have eq : (Matching.empty I G).holes.card = Fintype.card G := by
    rw [Matching.empty_holes,card_univ]
  have mp : 0 < (Matching.empty I G).holes.card := by rw [eq]; exact Fintype.card_pos
  obtain ⟨c,cost,done,run⟩ := process_exists size zero big lo ok mp
  obtain ⟨a,b,route⟩ := run.route size
  have limit := run.tends size
  have paid := (le_div_iff₀ (support_pos size x)).mp (run.bound size (by omega) ok mp)
  rw [eq] at paid
  exact ⟨c,cost,done,run,limit.1,limit.2,paid.trans (setup (by omega) big),a,b,route,route.result⟩

end ModularGame.Support
