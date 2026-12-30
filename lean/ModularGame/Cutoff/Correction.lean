import ModularGame.Cutoff.Core
import ModularGame.TemplateCut.Main

/-!
# Comparing corrections as subprobability kernels with a charge

The synchronized block uses the same completion map as its
conditional counterpart. The equivalence on tests includes every
possible returned pair of permutations.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching (I ⊕ I) G}
  {S : Finset G} {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F}
  {r : Report} {E : Answers I G}

def Corrected (h : Setup x S T w Λ L M F) (y : I → G) (Q : Matching (I ⊕ I) G)
    (a : Run (Pair I G)) :=
  ∃ r E J, TemplateCut.Coupled h y Q r E J ∧ a = ⟨J.out,J.cost⟩

theorem correct (old : Corrects h y Q r E) :
    ∃ b, Corrected h y Q b ∧
      Same (fun z => ∀ i, x i = z.1 i + z.2 i) ⟨E,r.cost⟩ b := by
  obtain ⟨J,coupled⟩ := old.synchronize
  let P := fun z : Pair I G => Completed h y Q r z.1 z.2
  have before : Outputs.Law P r.done E := old.law
  have after : Outputs.Law P J.done J.out := coupled.law
  refine ⟨_,⟨r,E,J,coupled,rfl⟩,Same.weaken (P:=P) ?_ (fun _ hz => hz.sum)⟩
  refine ⟨?_,?_,⟨r.pay,old.resolves.result.1.1,coupled.limits.1⟩,?_,coupled.cost_nonneg⟩
  · rw [done_eq before]
    exact before
  · rw [done_eq after]
    exact after
  intro u
  obtain ⟨μ,_,tests⟩ := coupled.same_limit
  exact ⟨μ u,tests u⟩

end ModularGame.Cutoff
