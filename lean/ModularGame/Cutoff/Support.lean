import ModularGame.Cutoff.Persistence
import ModularGame.Cutoff.Growing

/-!
# The support at finite cutoffs and in the limit

For every admitted common-cutoff construction a witness that occurs
with positive probability at any finite cutoff retains positive
limiting mass. The proof passes through actual products of child laws.
It requires no independence between an emitted tuple and the work
chosen after that tuple is seen.
-/
open Finset Filter
open scoped Classical
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {T w Λ L M F : ℕ}
  {a : Run (Pair I G)} {S : Finset G} {h : Setup x S T w Λ L M F}
  {kids : ChildRun.{u}}

theorem Returned.persists {K : AddSubgroup G} [Fintype K] [Fintype (G ⧸ K)]
    {d : Family h K} {calls : (G ⧸ K) → Run (Pair K K)}
    (run : Returned d calls a) (sub : ∀ i, Persists (Sums (d.z i)) (calls i)) :
    Persists (Sums x) a := by
  obtain ⟨f,continuation,rfl⟩ := run
  apply (persists_parallel (ok:=fun i => Sums (d.z i)) sub collect).bind
  rintro z ⟨v,hv,rfl⟩
  exact (continuation (collect v) (fun j => hv j)).growing

def Safe (kids : ChildRun.{u}) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    ∀ {y : H → H} {b : Run (Pair H H)}, kids H y b → Persists (Sums y) b

theorem Tree.persists [Nonempty I] (run : Tree kids x T w Λ a)
    (size : Fintype.card I = Fintype.card G) (sub : Safe kids) :
    Persists (Sums x) a := by
  cases run with
  | fourth _ act => exact Cutoff.persists (act.growing size)
  | @heavy L M H d c cost done E _ _ _ act =>
    exact (Cutoff.persists (a:=⟨E,cost⟩) ⟨(frequent act size).left,act.mono size⟩).add _
  | short _ _ act => exact (Cutoff.persists (act.growing size)).add _
  | @walk L M F S k a _ act =>
    exact retry_persists (a:=a.add (initCap (Fintype.card G) L Λ)) act.growing
  | subgroup _ _ post calls =>
    exact (post.persists (fun i => sub _ (calls i))).add _

theorem safe (w Λ j : ℕ) : Safe (children.{u} w Λ j) := by
  induction j with
  | zero =>
    intro H _ _ _ y b act
    exact False.elim act
  | succ j ih =>
    intro H _ _ _ y b act
    rw [children] at act
    exact act.persists rfl ih

theorem Uniform.persists (run : Uniform x w Λ a) (size : Fintype.card I = Fintype.card G) :
    Persists (Sums x) a := by
  obtain ⟨ne,tree⟩ := run
  let _ : Nonempty I := ne
  exact tree.persists size (safe _ _ _)

theorem Chosen.persists (run : Chosen x w Λ a) (size : Fintype.card I = Fintype.card G) :
    Persists (Sums x) a := by
  unfold Chosen at run
  split at run
  · exact run.persists size
  split at run
  · exact Cutoff.persists (run.growing size)
  exact Cutoff.persists (run.growing size)

/-- The same limiting measure describes the conditional and the
capped run. Its support is exactly the union of the finite supports
of the capped run. -/
def Shared {A : Type*} (P : A → Prop) (E : Kernel A) (a : Run A) :=
  ∃ μ, Moment P 1 μ ∧
    (∀ u, Tendsto (fun t => E t u) atTop (nhds (μ u)) ∧
      Tendsto (fun t => a.out t u) atTop (nhds (μ u))) ∧
    ∀ z, (0 < mass μ z ↔ ∃ t, 0 < mass (a.out t) z)

theorem shared {A : Type*} {P Q : A → Prop} {B : ℝ} {a : Run A}
    {E : Kernel A} {paid : ℕ → ℝ} (run : Persists Q a) (same : Same Q ⟨E,paid⟩ a)
    (result : Finishes P E paid B) : Shared P E a := by
  obtain ⟨μ,legal,lim⟩ := result.2.1
  have also (u : A → ℝ) : Tendsto (fun t => a.out t u) atTop (nhds (μ u)) :=
    (same.tests u).shared (lim u)
  refine ⟨μ,legal,fun u => ⟨lim u,also u⟩,?_⟩
  intro z
  exact run.support (fun v => if v = z then 1 else 0)
    (by intro i; split <;> norm_num) (also _)

theorem Shared.finite {A : Type*} {P : A → Prop} {a : Run A} {E : Kernel A}
    (run : Shared P E a) {z : A} {t : ℕ} (pos : 0 < mass (a.out t) z) :
    P z ∧ ∃ k, 0 < mass (E k) z := by
  obtain ⟨μ,legal,limits,supp⟩ := run
  have high := (supp z).mpr ⟨t,pos⟩
  have lim : Tendsto (fun k => mass (E k) z) atTop (nhds (mass μ z)) :=
    (limits _).1
  exact ⟨legal.supported high,(lim.eventually (lt_mem_nhds high)).exists⟩

open Adaptive

theorem uniform_support (size : Fintype.card I = Fintype.card G) (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    ∀ {r E p}, fifthTree x w (w^200) r E p →
      ∃ b, Uniform x w (w^200) b ∧ Same (Sums x) ⟨E,p⟩ b ∧
        Shared (fun z => Outputs.Emits (Fifth x w (w^200)) r z ∧ Sums x z) E b ∧
        Finishes (Sums x) b.out b.charge (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) := by
  intro n w r E p run
  obtain ⟨b,tree,same⟩ := uniform size run
  have result := (every_fifth size x run).2.2.2.2.1
  exact ⟨b,tree,same,shared (tree.persists size) same result,same.finishes result⟩

theorem adaptive_support (size : Fintype.card I = Fintype.card G) (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    ∀ {r E p}, selected x w (w^200) r E p →
      ∃ b, Chosen x w (w^200) b ∧ Same (Sums x) ⟨E,p⟩ b ∧
        Shared (fun z => Outputs.Emits (select x w (rounded n) (Fifth x w (w^200))) r z ∧
          Sums x z) E b ∧
        Printed x b (3*n*paperRate x*(w:ℝ)^5201) := by
  intro n w r E p run
  obtain ⟨b,tree,same,done⟩ := printed size x run
  have result := (every_adaptive size x run).2.2.2.2.1
  exact ⟨b,tree,same,shared (tree.persists size) same result,done⟩

end ModularGame.Cutoff
