import ModularGame.Cutoff.Early

/-!
# A common cutoff in the fourth-root branch

Hierarchy calls already use the common cap. For the other branch we
use the synchronized partial matching and charge its fixed completion
allowance only on successful delivery of the matching. The terminal
permutations can depend on the entire matching.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {w L : ℕ} {c : ℝ}
  {cost done : ℕ → ℝ} {E : Answers I G}

/-- Every completed hierarchy trace carries the claimed sum equations. -/
theorem frequent {H : Hierarchy.Profile G L} {d : G}
    (run : Hierarchy.Emits H x w (Fintype.card G) (Hierarchy.start d) c cost done E)
    (size : Fintype.card I = Fintype.card G) :
    Same (Sums x) ⟨E,cost⟩ ⟨E,cost⟩ := by
  have law : Outputs.Law (Sums x) done E := by
    intro t
    obtain ⟨ok,cap⟩ := run.law size t
    exact ⟨ok.weaken (fun _ h => h.choose_spec.result),cap⟩
  have tests := Grows.settles (run.mono size) law
  exact same_of_laws law law ⟨c,run.process.tends.1,run.process.tends.1⟩
    (fun u => ⟨_,(tests u).choose_spec,(tests u).choose_spec⟩) run.process.cost_nonneg

inductive Small (x : I → G) (L w : ℕ) : Run (Pair I G) → Prop
  | frequent {P : Hierarchy.Profile G L} {d : G} {c : ℝ} {cost done : ℕ → ℝ}
      {E : Answers I G} (counts : P.f = freq univ x) (inside : d ∈ P.Y)
      (emits : Hierarchy.Emits P x w (Fintype.card G) (Hierarchy.start d) c cost done E) :
      Small x L w ((Run.mk E cost).add (↑(Fintype.card G*w:ℕ)))
  | light {Z : Finset I} {first : Run (Matching I G)} {finish : Matching I G → Pair I G}
      (many : Fintype.card G ≤ 2*Z.card) (cap : ∀ v, freq Z x v ≤ min (L^2) Z.card)
      (delivery : Acquired x Z w (min (L^2) Z.card) L (Expected.tail (Fintype.card G) L)
        (Matching.empty I G) first)
      (complete : ∀ M, Partial.Route x Z w (min (L^2) Z.card) L
          (Expected.tail (Fintype.card G) L) (Matching.empty I G) M →
        ∃ z, Finished M x (finish M).1 (finish M).2 z ∧
          (z:ℝ) ≤ Expected.allowance (Fintype.card G) L) :
      Small x L w (first.bind (fun M => point (finish M) (Expected.allowance (Fintype.card G) L)))

theorem small (run : Fourth x L w c cost done E) (size : Fintype.card I = Fintype.card G) :
    ∃ b, Small x L w b ∧ Same (Sums x) ⟨E,cost⟩ b := by
  cases run with
  | frequent counts inside emits =>
    exact ⟨_,.frequent counts inside emits,(frequent emits size).add (Nat.cast_nonneg _)⟩
  | @light Z c cost done eval cut finish many cap delivery complete =>
    let _ := finite_matching I G
    obtain ⟨b,acq,cmp⟩ := acquire delivery size cap
    let pay := Expected.allowance (Fintype.card G) L
    let f (M : Matching I G) := point (finish M) pay
    have same := cmp.bind (f:=f) (g:=f) (R:=Sums x) (fun M route =>
      single (P:=Sums x) (x:=finish M) (c:=pay)
        (complete M route).choose_spec.1.1 (Nat.cast_nonneg _))
    have fee : (fun t => cost t + done t*pay) =
        fun t => cost t + cut (fun _ => pay) t := by
      funext t
      exact congrArg (cost t + ·) ((delivery.cut_law size cap t).1.constant pay).symm
    refine ⟨_,.light many cap acq complete,?_⟩
    rw [fee]
    exact same

end ModularGame.Cutoff
