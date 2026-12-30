import ModularGame.Outputs.Correction
import ModularGame.Outputs.Core
import ModularGame.Outputs.Repeat
import ModularGame.Outputs.EarlyPrice

/-!
# A common cutoff for a sequence of template operations

All operations receive the same cutoff. A parent which times out
incurs its own cost. It supplies no argument to its continuation,
so that neither the continuation's cost nor its output is counted.
-/
open Finset Filter
noncomputable section
namespace ModularGame.TemplateCut
open Template Reserve
universe u

structure Cap (A : Type*) where
  cost : ℕ → ℝ
  done : ℕ → ℝ
  out : Outputs.Kernel A

instance {A : Type*} : Inhabited (Cap A) :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ _ => 0⟩⟩

variable {A B : Type u} {l : Law A} {J : Cap A}

def Cap.fixed (l : Law A) : Cap A :=
  ⟨fun _ => l.cost, fun _ => 1, fun _ => l.mean⟩

def Cap.thenRun (J : Cap A) (H : A → Cap B) : Cap B :=
  ⟨fun t => J.cost t + J.out t (fun a => (H a).cost t),
   fun t => J.out t (fun a => (H a).done t),
   Outputs.thenDraw J.out (fun a => (H a).out)⟩

structure Valid (l : Law A) (J : Cap A) : Prop where
  law : Outputs.Law l.reaches J.done J.out
  grows : Outputs.Grows J.out
  cost_nonneg : ∀ t, 0 ≤ J.cost t
  cost_mono : Monotone J.cost
  price : Tendsto J.cost atTop (nhds l.cost)
  varies : ∀ {f : ℕ → A → ℝ} {g : A → ℝ},
    (∀ a, l.reaches a → Tendsto (fun t => f t a) atTop (nhds (g a))) →
      Tendsto (fun t => J.out t (f t)) atTop (nhds (l.mean g))

namespace Valid

theorem fixed (l : Law A) : Valid l (.fixed l) :=
  ⟨fun _ => ⟨CorrectionKernel.tree l,le_rfl⟩,Outputs.Grows.fixed l.mean,
    fun _ => l.nonneg,monotone_const,tendsto_const_nhds,
    fun {_ _} lim => (CorrectionKernel.tree l).tends lim⟩

variable (q : Valid l J)
include q

theorem ends : Tendsto J.done atTop (nhds 1) := by
  have lim := q.varies (f:=fun _ _ => 1) (g:=fun _ => 1) (fun _ _ => tendsto_const_nhds)
  have mass (t : ℕ) : J.out t (fun _ => 1) = J.done t :=
    ((q.law t).1.constant 1).trans (mul_one _)
  simpa only [mass,Law.mean_const] using lim

theorem cost_le (t : ℕ) : J.cost t ≤ l.cost :=
  ge_of_tendsto q.price ((eventually_ge_atTop t).mono (fun _ h => q.cost_mono h))

theorem dominated {f : A → ℝ} (nn : ∀ a, l.reaches a → 0 ≤ f a) (t : ℕ) :
    J.out t f ≤ l.mean f := by
  have lim := q.varies (f:=fun _ => f) (g:=f) (fun _ _ => tendsto_const_nhds)
  exact ge_of_tendsto lim
    ((eventually_ge_atTop t).mono (fun _ h => q.grows.supported q.law nn h))

theorem thenRun {k : A → Law B} {H : A → Cap B}
    (child : ∀ a, l.reaches a → Valid (k a) (H a)) :
    Valid (l.bind k) (J.thenRun H) := by
  have law (a : A) (ha : l.reaches a) :
      Outputs.Law (l.bind k).reaches (H a).done (H a).out :=
    (child a ha).law.weaken _ (fun z hz => (Law.reaches_bind _ _ _).mpr ⟨a,ha,hz⟩)
  refine ⟨q.law.bind (F:=fun a => (H a).out) law,
    q.grows.bind q.law (F:=fun a => (H a).out) law (fun a ha => (child a ha).grows),
    ?_,?_,?_,?_⟩
  · intro t
    exact add_nonneg (q.cost_nonneg t)
      (cut_nonnegative (q.law t).1 (fun a ha => (child a ha).cost_nonneg t))
  · intro i j ij
    have le := q.grows.supported q.law
      (u:=fun a => (H a).cost i) (fun a ha => (child a ha).cost_nonneg i) ij
    exact add_le_add (q.cost_mono ij)
      (le.trans ((q.law j).1.mono fun a ha => (child a ha).cost_mono ij))
  · rw [Law.cost_bind]
    exact q.price.add (q.varies (f:=fun t a => (H a).cost t)
      (g:=fun a => (k a).cost) (fun a ha => (child a ha).price))
  intro f g lim
  rw [Law.mean_bind]
  apply q.varies (f:=fun t a => (H a).out t (f t)) (g:=fun a => (k a).mean g)
  intro a ha
  exact (child a ha).varies (f:=f) (g:=g) fun b hb =>
    lim b ((Law.reaches_bind _ _ _).mpr ⟨a,ha,hb⟩)

end Valid
end ModularGame.TemplateCut
