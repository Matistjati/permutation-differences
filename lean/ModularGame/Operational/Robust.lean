import ModularGame.Operational.Routing
import ModularGame.Long.FlowMain

/-!
# An analysis event certifying every legal routing

A bound on the test energies and the total lost supply give a
comparison flow independently of the choices made by Dinitz. The
test energies never enter the choice of the routing or its output.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Operational
open Samples Smooth Long

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {D U : Finset G} {μ : G → ℝ} {k j d r Q R B C : ℕ} {η K A τ : ℝ}
  {tests : List (Flow.Stage G)} {σ : Equiv.Perm G} {x : α → G}

def Robust (σ : Equiv.Perm G) (x : α → G) (D : Finset G) (B C : ℕ) (A τ : ℝ)
    (h : G) (z : Draws α U Q j) :=
  Low (uses U Q j σ x h) τ z ∧
  energy (weights (sample U Q (touch σ x j) h) z) ≤
    8*visitBound U.card (Fintype.card G) (Fintype.card α) Q j A ∧
  ∀ (bp : 0 < B) (cp : 0 < C) (run : Routing (Blocking.trial D σ x h z bp cp)),
    run.value = (U.card*Q+1)/2

theorem robust_tail (a : Scheme D d k r Q μ tests)
    (small : ∀ p ∈ tests, p.1 ≤ Q) (inj : Function.Injective x) (σ : Equiv.Perm G)
    (base : ∀ t, quad ((short (law x) σ j).row t) * d ≤ η)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ A)
    (b : Trial U.card (Fintype.card G) (Fintype.card α) Q j d k r R B C K A η τ) :
    avg (fun h => avg (fun z : Draws α U Q j => flag (¬ Robust σ x D B C A τ h z))) ≤
      3/4 := by
  let N := U.card * (Q:ℝ)
  have up : 0 < U.card := Nat.pos_of_mul_pos_right (show 0 < U.card*Q by have := b.many; omega)
  have kp := nonneg_of_mul_nonneg_right (b.ap.trans b.flat) (Nat.cast_pos.mpr up)
  have qp := a.last.1
  have pos : 0 < N := by unfold N; positivity
  have bound : 0 ≤ limit r K η := by unfold limit; have := b.ep; positivity
  have good := a.tail small x σ base b.ep flat b.ap b.flat b.upper up
  have dropped : avg (fun h => avg (fun z : Draws α U Q j =>
      flag (N/8 < loss σ x h z))) ≤ 1/8 := by
    refine two_markov (fun h z => loss σ x h z)
      (fun _ _ => sum_nonneg fun _ _ => flag_nn _) (by positivity) ?_
    have le := (walk_loss U Q j σ x).trans (mul_le_mul_of_nonneg_left b.losses pos.le)
    unfold N
    linarith only [le]
  have line (h : G) (z : Draws α U Q j) : flag (¬ Robust σ x D B C A τ h z) ≤
      flag (¬ FlowReady σ x D B C A τ h z) + flag (N/8 < loss σ x h z) +
      flag (¬ Bounded (counts (walks U Q j σ x h) z) N (limit r K η) Q tests) := by
    unfold flag
    split_ifs <;> norm_num
    rename_i bad ready low tests'
    refine bad ⟨ready.1,ready.2.1,?_⟩
    intro bp cp run
    have mass : 7*(U.card*Q) ≤ 8*∑ v, available σ x h z v := by
      rw [available,freq_sum]
      have enough : 7*N ≤ 8*(survivors σ x h z).card := by
        unfold N at *
        linarith only [loss_eq σ x h z,low]
      unfold N at enough
      exact_mod_cast enough
    have cut := a.bounded tests' (fun w => Nat.cast_nonneg (available σ x h z w))
      (fun w => available_le h w z)
    unfold N at cut
    rw [← Nat.cast_mul] at cut
    exact run.reaches a b.many bound b.cover cut mass b.sink b.gate
  have all := Samples.mono (fun h => Samples.mono (line h))
  simp only [Samples.add] at all
  change avg (fun h => avg (fun z => flag (¬ Bounded (counts (walks U Q j σ x h) z)
    N (limit r K η) Q tests))) ≤ 1/8 at good
  linarith only [all,dropped,good,flow_trial a small inj σ base flat b]

end ModularGame.Operational
