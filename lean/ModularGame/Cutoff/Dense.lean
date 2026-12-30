import ModularGame.Cutoff.Early

/-!
# Dense support and the outer restart

These two calculations cover the direct fallback of the selector
and the varying restart used for the entire walk attempt.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w : ℕ}
  {r : Report} {E : Answers I G} {paid : ℕ → ℝ} {a : Run (Pair I G)}

def Saturated (x : I → G) (w : ℕ) (a : Run (Pair I G)) :=
  ∃ c cost done E pay ready F,
    Operational.Early.Paired x w (Matching.empty I G) c cost done E pay ready F ∧ a = ⟨F,pay⟩

theorem dense (size : Fintype.card I = Fintype.card G) (run : denseTree x w r E paid) :
    ∃ b, Saturated x w b ∧ Same (Sums x) ⟨E,paid⟩ b := by
  obtain ⟨old,rfl,_⟩ := run
  obtain ⟨pay,ready,F,act⟩ := Operational.Early.synchronize_dense old
  let P := fun z : Pair I G => Support.Route x w (Matching.empty I G) z.1 z.2
  have l : Outputs.Law P r.done E := old.law size
  have q : Outputs.Law P ready F := act.law size
  refine ⟨_,⟨_,_,_,_,_,_,_,act,rfl⟩,Same.weaken (P:=P)
    (same_of_laws l q ⟨_,(old.process.tends size).1,(act.tends size).1⟩ ?_
      (act.price size)) (fun _ hz => hz.result)⟩
  exact fun u => act.same_limit size (f:=fun _ => u) (g:=u) (fun _ => tendsto_const_nhds)

theorem overhead_nonneg (n L Λ : ℕ) : 0 ≤ initCap n L Λ := by
  unfold initCap
  positivity

theorem restart [Nonempty I] {S : Finset G} {T Λ L M F : ℕ} {h : Setup x S T w Λ L M F}
    {k : Kit I} (run : Pool h k r E) (same : Same (Sums x) ⟨E,r.cost⟩ a) :
    Same (Sums x)
      ⟨Outputs.retry r.done E,(r.add (initCap (Fintype.card G) L Λ)).retry.cost⟩
      (a.add (initCap (Fintype.card G) L Λ)).retry := by
  obtain ⟨⟨lim,_,_,hi,_⟩,lo⟩ := run.used.check
  have eq := done_eq run.check.1 r.cost
  have once := same.add (overhead_nonneg (Fintype.card G) L Λ)
  have both := once.retry lo hi (eq.symm ▸ lim.2)
  unfold Run.retry at both
  change Same (Sums x)
    ⟨Outputs.retry (Run.mk E r.cost).done E,
      fun t => Samples.restart ((Run.mk E r.cost).done t)
        ((r.add (initCap (Fintype.card G) L Λ)).cost t) t⟩ _ at both
  rw [eq] at both
  exact both

end ModularGame.Cutoff
