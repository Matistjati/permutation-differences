import ModularGame.TemplateCut.Block
import ModularGame.TemplateCut.Retry

/-!
# Template correction with all retries capped at the same integer

For each original correction law keep the same problem, starting
state, block, and completion rule. Each request inside a fill now
has a cutoff. An interrupted request ends the entire execution.
The new law and mean charge converge to the original limits.
-/
open Finset Filter
noncomputable section
namespace ModularGame
open Matching Template Hierarchy Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching (I ⊕ I) G}
  {S : Finset G} {T w Λ L M F : ℕ}

namespace TemplateCut

def Coupled (h : Setup x S T w Λ L M F) (y : I → G) (Q : Matching (I ⊕ I) G)
    (r : Report) (E : Outputs.Answers I G) (J : Cap (Outputs.Pair I G)) :=
  ∃ (P : Problem G) (B : State G) (l : Law (State G))
      (send : State G → Outputs.Pair I G) (W : Cap (State G)),
    IsProblem h.size.scales x S P ∧ Represents Q (Sum.elim x y) B ∧ Within P B ∧
    Correction P B x l ∧ r = correctionReport P l ∧
    (∀ N, l.reaches N → finished P N → ∃ z,
      Finish N P.L x (send N).1 (send N).2 z ∧ z ≤ P.finish) ∧
    E = CorrectionKernel.eval l (finished P) send ∧ Block P P.rounds B l W ∧
    J = W.retry (finished P) send P.setUp P.finish

end TemplateCut

variable {h : Setup x S T w Λ L M F} {r : Report} {E : Outputs.Answers I G}
  {J : TemplateCut.Cap (Outputs.Pair I G)}

theorem Reserve.Corrects.synchronize (old : Corrects h y Q r E) :
    ∃ J, TemplateCut.Coupled h y Q r E J := by
  obtain ⟨P,B,l,send,prob,rep,within,act,rfl,output,rfl⟩ := old
  obtain ⟨W,run⟩ := TemplateCut.block act.run
  exact ⟨_,P,B,l,send,W,prob,rep,within,act,rfl,output,rfl,run,rfl⟩

namespace TemplateCut.Coupled
variable (q : Coupled h y Q r E J)
include q

theorem original : Corrects h y Q r E := by
  obtain ⟨P,B,l,send,_,prob,rep,within,act,eq,output,eqE,_⟩ := q
  exact ⟨P,B,l,send,prob,rep,within,act,eq,output,eqE⟩

theorem law :
    Outputs.Law (fun z => Completed h y Q r z.1 z.2) J.done J.out := by
  obtain ⟨P,B,l,send,W,prob,rep,within,act,rfl,output,_,run,rfl⟩ := q
  apply run.valid.retry_law
  intro N reached done
  obtain ⟨z,finish,small⟩ := output N reached done
  exact ⟨P,B,l,N,z,prob,rep,within,act,rfl,reached,done,finish,small⟩

theorem grows : Outputs.Grows J.out := by
  obtain ⟨P,B,l,send,W,_,_,_,_,_,_,_,run,rfl⟩ := q
  exact run.valid.retry_grows _ _ _ _

theorem cost_nonneg (t : ℕ) : 0 ≤ J.cost t := by
  obtain ⟨P,B,l,send,W,_,_,_,_,_,_,_,run,rfl⟩ := q
  exact run.valid.retry_cost_nonneg _ _ _ _ t

theorem cost_mono : Monotone J.cost := by
  obtain ⟨P,B,l,send,W,_,_,_,_,_,_,_,run,rfl⟩ := q
  exact run.valid.retry_cost_mono _ _ _ _

theorem cost_le (t : ℕ) : J.cost t ≤ r.cost t := by
  obtain ⟨P,B,l,send,W,_,_,_,_,rfl,_,_,run,rfl⟩ := q
  exact run.valid.retry_cost_le _ _ _ _ t

theorem done_le (t : ℕ) : J.done t ≤ r.done t := by
  obtain ⟨P,B,l,send,W,_,_,_,_,rfl,_,_,run,rfl⟩ := q
  exact run.valid.retry_done_le _ _ _ _ t

theorem dominated {f : Outputs.Pair I G → ℝ} (nn : ∀ a, 0 ≤ f a) (t : ℕ) :
    J.out t f ≤ E t f := by
  obtain ⟨P,B,l,send,W,_,_,_,_,_,_,rfl,run,rfl⟩ := q
  exact run.valid.retry_dominated _ _ _ _ nn t

theorem limits : Tendsto J.cost atTop (nhds r.pay) ∧ Tendsto J.done atTop (nhds 1) := by
  obtain ⟨P,B,l,send,W,_,_,_,act,rfl,_,_,run,rfl⟩ := q
  exact ⟨run.valid.retry_price _ _ _ _ act.account.chance,
    run.valid.retry_ends _ _ _ _ act.account.chance⟩

theorem varies {f : ℕ → Outputs.Pair I G → ℝ} {g : Outputs.Pair I G → ℝ}
    (lim : ∀ z, Completed h y Q r z.1 z.2 →
      Tendsto (fun t => f t z) atTop (nhds (g z))) :
    ∃ b, Tendsto (fun t => E t g) atTop (nhds b) ∧
      Tendsto (fun t => J.out t (f t)) atTop (nhds b) := by
  obtain ⟨P,B,l,send,W,prob,rep,within,act,rfl,output,rfl,run,rfl⟩ := q
  have pos : 0 < l.prob (finished P) := (by norm_num : (0:ℝ) < 1/2).trans_le act.account.chance
  refine ⟨_,l.restart_limit _ pos (CorrectionKernel.payoff l (finished P) send g),?_⟩
  apply run.valid.retry_varies _ _ _ _ act.account.chance (f:=f) (g:=g)
  intro N reached done
  obtain ⟨z,finish,small⟩ := output N reached done
  exact lim (send N) ⟨P,B,l,N,z,prob,rep,within,act,rfl,reached,done,finish,small⟩

theorem same_limit :
    ∃ μ, Support.Moment (fun z => Completed h y Q r z.1 z.2) 1 μ ∧ ∀ u,
      Tendsto (fun t => E t u) atTop (nhds (μ u)) ∧
      Tendsto (fun t => J.out t u) atTop (nhds (μ u)) := by
  obtain ⟨μ,valid,lim⟩ := (q.grows.settles q.law).limit q.law q.limits.2
  refine ⟨μ,valid,?_⟩
  intro u
  obtain ⟨b,old,new⟩ := q.varies (f:=fun _ => u) (g:=u) (fun _ _ => tendsto_const_nhds)
  exact ⟨(tendsto_nhds_unique new (lim u)) ▸ old,lim u⟩

end TemplateCut.Coupled
end ModularGame
