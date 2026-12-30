import ModularGame.Blocking.Half
import ModularGame.Long.Supply

/-!
# Partial flow for the surviving packets of a continuation trial

The target in the trial is ⌈F/2⌉, where F counts the original
packets. Even after discards, the cut argument gives a reference
flow of value ⌊3F/4⌋. This is sufficient for the stronger distance
estimate in this development. Thus the charged algorithm yields
the precise continuation guarantees used in the trial.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Blocking
open Long Flow Flow.Split

variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  {D U : Finset G} {μ : G → ℝ} {k d r Q R B C : ℕ} {tests : List (Flow.Stage G)}

theorem continue_flow {P : ℝ} (N : Data G) (a : Scheme N.D d k r Q μ tests)
    (many : 2 ≤ N.F) (pp : 0 ≤ P) (cap : Q ≤ R*d)
    (b : Bounded (fun v => (N.s v:ℝ)) N.F P Q tests)
    (kept : 7*N.F ≤ 8*∑ v, N.s v)
    (exit : 2*(r+1:ℝ)*P ≤ N.B)
    (gate : (N.B:ℝ)+2*r*(r+1:ℝ)*(4*k*P*R) ≤ N.C) :
    ∃ V, Done N ((N.F+1)/2) ((N.F+1)/2) V := by
  have np : 0 < (N.F:ℝ) := by exact_mod_cast (show 0 < N.F by omega)
  have path := a.chain np pp (fun v => Nat.cast_nonneg (N.s v)) cap b
  have last : energy (applyKernel (fun v => (N.s v:ℝ)) μ) ≤ N.F*P :=
    le_of_mul_le_mul_right (b (Q,μ) a.last.2.2.1) (Nat.cast_pos.mpr a.last.1)
  have room : (↑(3*N.F/4:ℕ):ℝ)+(N.F:ℝ)/8 ≤ ∑ v, (N.s v:ℝ) := by
    have low : 8*(↑(3*N.F/4:ℕ):ℝ)+N.F ≤ 8*∑ v, (N.s v:ℝ) := by
      exact_mod_cast (show 8*(3*N.F/4)+N.F ≤ 8*∑ v,N.s v by omega)
    linarith only [low]
  obtain ⟨_,ok⟩ := path.integral np (by positivity) last room exit gate N.σ
  obtain ⟨j,V,out,_,hits⟩ := attempt N ((N.F+1)/2) (by omega)
  have eq := hits _ _ (reference (N:=N) ok (by omega)) (by omega) (by omega) (by omega)
  subst j
  exact ⟨V,out⟩

open Samples Smooth
variable {α : Type*} {j : ℕ} {η K : ℝ} {σ : Equiv.Perm G} {x : α → G}

def trial (D : Finset G) (σ : Equiv.Perm G) (x : α → G) (h : G) (z : Draws α U Q j)
    (bp : 0 < B) (cp : 0 < C) : Data G where
  s := available σ x h z
  D := D
  σ := σ
  F := U.card*Q
  B := B
  C := C
  bp := bp
  cp := cp
  bound := by
    rw [available,freq_sum]
    simpa [Index] using card_le_univ (survivors σ x h z)

theorem extend (a : Scheme D d k r Q μ tests)
    (h : G) (z : Draws α U Q j) (many : 2 ≤ U.card*Q) (pp : 0 ≤ limit r K η) (cap : Q ≤ R*d)
    (b : Bounded (counts (walks U Q j σ x h) z) (U.card*(Q:ℝ)) (limit r K η) Q tests)
    (kept : loss σ x h z ≤ U.card*(Q:ℝ)/8)
    (exit : 2*(r+1:ℝ)*limit r K η ≤ B)
    (gate : (B:ℝ)+2*r*(r+1:ℝ)*(4*k*limit r K η*R) ≤ C)
    (bp : 0 < B) (cp : 0 < C) (room : 8*U.card*C ≤ U.card*Q) :
    ∃ V : Multiset (Journey D σ),
      Done (trial D σ x h z bp cp) ((U.card*Q+1)/2) ((U.card*Q+1)/2) V ∧
      Long.Paths (available σ x h z) D U ((U.card*Q+1)/2) B C σ
        (Long.clear (Flow.Split.kept V C) U) ∧
      U.card*Q ≤ 4*(Long.clear (Flow.Split.kept V C) U).card := by
  let N := trial D σ x h z bp cp
  have mass : 7*N.F ≤ 8*∑ v, N.s v := by
    change 7*(U.card*Q) ≤ 8*∑ v, available σ x h z v
    rw [available,freq_sum]
    have low : 7*(U.card*(Q:ℝ)) ≤ 8*(survivors σ x h z).card := by
      linarith only [loss_eq σ x h z,kept]
    exact_mod_cast low
  have cut := a.bounded b (fun w => Nat.cast_nonneg (available σ x h z w))
    (fun w => available_le h w z)
  rw [← Nat.cast_mul] at cut
  obtain ⟨V,out⟩ := continue_flow N a many pp cap cut mass exit gate
  have ok : Long.Paths (available σ x h z) D U ((U.card*Q+1)/2) B C σ
      (Long.clear (Flow.Split.kept V C) U) := out.paths U
  have size := ok.many
  rw [mul_assoc] at room
  exact ⟨V,out,ok,by omega⟩

end ModularGame.Blocking
