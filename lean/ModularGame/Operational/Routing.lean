import ModularGame.Blocking.Stream
import ModularGame.Long.FlowTrial

/-!
# An unconditional blocking-flow attempt

Fix an arbitrary legal Dinitz run before applying the cut argument.
Its actual gates, links, stack operations and output paths are
recorded. The cutoff and cost bound hold even when the target is
missed. A comparison flow of value ⌊3F/4⌋ suffices for every run.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Operational
open Blocking Flow Flow.Split Long

variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  {N : Data G} {D U : Finset G} {μ : G → ℝ} {k d r Q R B C : ℕ} {tests : List (Flow.Stage G)}

structure Routing (N : Data G) where
  value : ℕ
  edges : Arc G → ℕ
  depth : ℕ
  work : ℕ
  walks : Multiset (Journey N.D N.σ)
  steps : ℕ
  pops : ℕ
  trace : Run N ((N.F+1)/2) 0 (fun _ => 0) value edges depth work
  streamed : Streaming.Streams N edges walks steps pops

def route (N : Data G) (fp : 0 < N.F) : Routing N :=
  let runs := Blocking.run (zero N) (Nat.zero_le ((N.F+1)/2))
  let trace := runs.choose_spec.choose_spec.choose_spec.choose_spec
  let out := Streaming.finish_online fp trace
  ⟨_,_,_,_,_,_,_,trace,out.choose_spec.choose_spec.choose_spec.1⟩

namespace Routing

def spent (a : Routing N) : ℕ :=
  charge N a.work (a.steps+a.pops+cost a.walks) a.walks

theorem cost_bound (a : Routing N) (fp : 0 < N.F) : a.spent ≤ N.budget := by
  obtain ⟨out,_,_,cap⟩ := a.streamed.bound (a.trace.bound (zero _)).ok
  have bound := charged fp a.trace out
  unfold spent charge
  unfold charge at bound
  omega

theorem paths (a : Routing N) (U : Finset G) :
    Long.Paths N.s N.D U a.value N.B N.C N.σ (Long.clear (kept a.walks N.C) U) :=
  (a.streamed.bound (a.trace.bound (zero _)).ok).1.paths U

theorem reaches (run : Routing N) {P : ℝ} (a : Scheme N.D d k r Q μ tests)
    (many : 2 ≤ N.F) (pp : 0 ≤ P) (cap : Q ≤ R*d)
    (b : Bounded (fun v => (N.s v:ℝ)) N.F P Q tests)
    (retain : 7*N.F ≤ 8*∑ v, N.s v)
    (exit : 2*(r+1:ℝ)*P ≤ N.B)
    (gate : (N.B:ℝ)+2*r*(r+1:ℝ)*(4*k*P*R) ≤ N.C) :
    run.value = (N.F+1)/2 := by
  have np : 0 < (N.F:ℝ) := by exact_mod_cast (show 0 < N.F by omega)
  have path := a.chain np pp (fun v => Nat.cast_nonneg (N.s v)) cap b
  have last : energy (applyKernel (fun v => (N.s v:ℝ)) μ) ≤ N.F*P :=
    le_of_mul_le_mul_right (b (Q,μ) a.last.2.2.1) (Nat.cast_pos.mpr a.last.1)
  have room : (↑(3*N.F/4:ℕ):ℝ)+(N.F:ℝ)/8 ≤ ∑ v, (N.s v:ℝ) := by
    have low : 8*(↑(3*N.F/4:ℕ):ℝ)+N.F ≤ 8*∑ v, (N.s v:ℝ) := by
      exact_mod_cast (show 8*(3*N.F/4)+N.F ≤ 8*∑ v,N.s v by omega)
    linarith only [low]
  obtain ⟨_,ok⟩ := path.integral np (by positivity) last room exit gate N.σ
  exact run.trace.succeeds (zero _) ok (by omega) (by omega) (by omega)

end Routing
end ModularGame.Operational
