import ModularGame.Blocking.Main
import ModularGame.Long.Visits

/-!
# The reflected experiment with flow continuations

The four joint events concern survival, all packet loads, visit
energy and existence of a short integral path family. The supply
is the actual first-stage packet count. The routing certificate
contains the blocking phases and charged path decomposition.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {D U : Finset G} {μ : G → ℝ} {k j d r Q R B C : ℕ} {η K A τ : ℝ}
  {tests : List (Flow.Stage G)} {σ : Equiv.Perm G} {x : α → G}

def Delivered (σ : Equiv.Perm G) (x : α → G) (D : Finset G) (B C : ℕ)
    (h : G) (z : Draws α U Q j) (V : Multiset (Flow.Split.Journey D σ)) :=
  ∃ (bp : 0 < B) (cp : 0 < C) (P : Multiset (Flow.Split.Journey D σ)),
    Blocking.Done (Blocking.trial D σ x h z bp cp) ((U.card*Q+1)/2) ((U.card*Q+1)/2) P ∧
    V = clear (Flow.Split.kept P C) U

def FlowReady (σ : Equiv.Perm G) (x : α → G) (D : Finset G) (B C : ℕ) (A τ : ℝ)
    (h : G) (z : Draws α U Q j) :=
  Low (uses U Q j σ x h) τ z ∧
  energy (weights (sample U Q (touch σ x j) h) z) ≤
    8*visitBound U.card (Fintype.card G) (Fintype.card α) Q j A ∧
  ∃ V, Paths (available σ x h z) D U ((U.card*Q+1)/2) B C σ V ∧
    U.card*Q ≤ 4*V.card ∧ Delivered σ x D B C h z V

structure Trial (m n a Q j d k r R B C : ℕ) (K A η τ : ℝ) : Prop where
  many : 2 ≤ m*Q
  upper : m*Q ≤ n
  flat : A ≤ m*K
  ap : 0 ≤ A
  ep : 1 ≤ η
  cover : Q ≤ R*d
  sink : 2*(r+1:ℝ)*limit r K η ≤ B
  gate : (B:ℝ)+2*r*(r+1:ℝ)*(4*k*limit r K η*R) ≤ C
  bp : 0 < B
  cp : 0 < C
  room : 8*m*C ≤ m*Q
  losses : errorRate j m n a ≤ 1/64
  loads : (a+(n:ℝ))*Real.exp (2*intensity m a Q j-τ) ≤ 1/8

theorem flow_trial (a : Scheme D d k r Q μ tests)
    (small : ∀ p ∈ tests, p.1 ≤ Q) (inj : Function.Injective x) (σ : Equiv.Perm G)
    (base : ∀ t, quad ((short (law x) σ j).row t) * d ≤ η)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ A)
    (b : Trial U.card (Fintype.card G) (Fintype.card α) Q j d k r R B C K A η τ) :
    avg (fun h => avg (fun z : Draws α U Q j => flag (¬ FlowReady σ x D B C A τ h z))) ≤
      1/2 := by
  let N := U.card * (Q:ℝ)
  let Y (h : G) (z : Draws α U Q j) := energy (weights (sample U Q (touch σ x j) h) z)
  let T := 8*visitBound U.card (Fintype.card G) (Fintype.card α) Q j A
  have up : 0 < U.card := Nat.pos_of_mul_pos_right (show 0 < U.card*Q by have := b.many; omega)
  have kp := nonneg_of_mul_nonneg_right (b.ap.trans b.flat) (Nat.cast_pos.mpr up)
  have qp := a.last.1
  have pos : 0 < N := by unfold N; positivity
  have bound : 0 ≤ limit r K η := by unfold limit; have := b.ep; positivity
  have good := a.tail small x σ base b.ep flat b.ap b.flat b.upper up
  have rare : avg (fun h => avg (fun z => flag (T < Y h z))) ≤ 1/8 := by
    have tp : 0 < T := by unfold T visitBound; have := b.ap; positivity
    apply two_markov Y (fun _ _ => energy_nn _) tp
    exact (first_visits inj σ flat b.ap Q j).trans_eq (by unfold T; ring)
  have dropped : avg (fun h => avg (fun z : Draws α U Q j =>
      flag (N/8 < loss σ x h z))) ≤ 1/8 := by
    refine two_markov (fun h z => loss σ x h z)
      (fun _ _ => sum_nonneg fun _ _ => flag_nn _) (by positivity) ?_
    have le := (walk_loss U Q j σ x).trans (mul_le_mul_of_nonneg_left b.losses pos.le)
    unfold N
    linarith only [le]
  have overloaded := (simultaneous U Q j σ x τ).trans b.loads
  have line (h : G) (z : Draws α U Q j) : flag (¬ FlowReady σ x D B C A τ h z) ≤
      flag (¬ Low (uses U Q j σ x h) τ z) + flag (N/8 < loss σ x h z) +
      flag (T < Y h z) + flag (¬ Bounded (counts (walks U Q j σ x h) z)
        N (limit r K η) Q tests) := by
    unfold flag
    split_ifs <;> norm_num
    rename_i bad low small few tests'
    obtain ⟨P,trace,route,enough⟩ := Blocking.extend a h z b.many bound b.cover tests'
      (not_lt.mp small) b.sink b.gate b.bp b.cp b.room
    exact bad ⟨low,not_lt.mp few,_,route,enough,b.bp,b.cp,P,trace,rfl⟩
  have all := mono (fun h => mono (line h))
  simp only [Samples.add] at all
  change avg (fun h => avg (fun z => flag (¬ Bounded (counts (walks U Q j σ x h) z)
    N (limit r K η) Q tests))) ≤ 1/8 at good
  linarith only [all,overloaded,dropped,rare,good]

end ModularGame.Long
