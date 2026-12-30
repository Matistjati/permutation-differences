import ModularGame.Hierarchy.Process

/-!
# An individual execution of the frequent-value process

Every complete legal run yields an ordered witness. In addition
to the expected charge bound, the finite branching proof provides
a particular successful execution whose charge is no larger than
the limiting mean.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : State G} {L D h : ℕ} {P : Profile G L} {x : I → G}
  {a b : I ≃ G} {z : ℕ} {c : ℝ} {cost done : ℕ → ℝ}

inductive Route (P : Profile G L) (x : I → G) (h : ℕ) :
    ℕ → State G → (I ≃ G) → (I ≃ G) → ℕ → Prop
  | finish {D : ℕ} {M : State G} {a b : I ≃ G} {t : ℕ}
      (clean : M.error (P.allow D) = 0) (last : D ≤ L)
      (solved : Finish M L x a b t) :
      Route P x h D M a b t
  | restart {D : ℕ} {M : State G} {a b : I ≃ G} {z : ℕ}
      (clean : M.error (P.allow D) = 0) (large : L < D)
      (child : Route P x h (halve D) M a b z) :
      Route P x h D M a b (Fintype.card G*h+z)
  | trial {D : ℕ} {M : State G} {q : Draw G} {a b : I ≃ G} {z : ℕ}
      (active : 0 < M.error (P.allow D)) (rule : Rule P D M q) (j : Atom G) (mem : j ∈ q.flat)
      (child : Route P x h D (q.next j.1) a b z) :
      Route P x h D M a b (q.cost j.1+z)

theorem Route.result (run : Route P x h D M a b z) : ∀ i, x i = a i + b i := by
  induction run with
  | finish _ _ solved => exact solved.result
  | restart _ _ _ ih => exact ih
  | trial _ _ _ _ _ ih => exact ih

theorem Draw.cheap {g : G → ℕ} {q : Draw G} (nonempty : 0 < q.den)
    (success : 0 < (q.good M g).card) (c : Atom G → ℝ) :
    ∃ j ∈ q.good M g, q.cost j.1 + c j ≤ Retry.mean q.flat (q.good M g) q.fee c := by
  apply exists_le_of_sum_le (card_pos.mp success)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Retry.mean,Draw.fee_total nonempty,
    mul_div_cancel₀ _ (show ((q.good M g).card:ℝ) ≠ 0 by positivity)]
  apply add_le_add_left
  rw [← Nat.cast_sum,← Draw.expand]
  exact Nat.cast_le.mpr (sum_le_sum_of_subset (q.sub _ _))

theorem Process.route (run : Process P x h D M c cost done) :
    ∃ a b z, Route P x h D M a b z ∧ (z:ℝ) ≤ c := by
  induction run with
  | finish clean last solved => exact ⟨_,_,_,.finish clean last solved,le_rfl⟩
  | restart clean large _ ih =>
    obtain ⟨a,b,z,sub,cheap⟩ := ih
    exact ⟨a,b,_,.restart clean large sub,by rw [Nat.cast_add]; exact add_le_add le_rfl cheap⟩
  | @trial D M q c cost done ep rule pos success _ _ ih =>
    obtain ⟨j,hj,bound⟩ := Draw.cheap pos success c
    obtain ⟨a,b,z,sub,cheap⟩ := ih j hj
    exact ⟨a,b,_,.trial ep rule j (q.sub _ _ hj) sub,by
      rw [Nat.cast_add]
      exact (add_le_add le_rfl cheap).trans bound⟩

end ModularGame.Hierarchy
