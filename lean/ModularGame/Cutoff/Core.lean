import ModularGame.Outputs.Main
import ModularGame.Outputs.EarlyPrice

/-!
# Comparing cutoff laws before and after capping the inner trades

A run carries its mean charge and the subprobability distribution of
its answer at every cutoff. The success mass is derived from the law.
The relation below compares the limiting cost and the limiting result
of each test. It does not impose monotonicity on restarted experiments.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

def Common (a b : ℕ → ℝ) :=
  ∃ c, Tendsto a atTop (nhds c) ∧ Tendsto b atTop (nhds c)

namespace Common

variable {a b d e : ℕ → ℝ}

theorem shared {c : ℝ} (h : Common a b) (lim : Tendsto a atTop (nhds c)) :
    Tendsto b atTop (nhds c) := by
  obtain ⟨l,u,v⟩ := h
  exact tendsto_nhds_unique u lim ▸ v

theorem const (c : ℝ) : Common (fun _ => c) (fun _ => c) :=
  ⟨_,tendsto_const_nhds,tendsto_const_nhds⟩

theorem add (h : Common a b) (g : Common d e) :
    Common (fun t => a t+d t) (fun t => b t+e t) := by
  obtain ⟨_,u,v⟩ := h
  obtain ⟨_,p,q⟩ := g
  exact ⟨_,u.add p,v.add q⟩

theorem mul (h : Common a b) (g : Common d e) :
    Common (fun t => a t*d t) (fun t => b t*e t) := by
  obtain ⟨_,u,v⟩ := h
  obtain ⟨_,p,q⟩ := g
  exact ⟨_,u.mul p,v.mul q⟩

theorem sum {J : Type*} [Fintype J] {u v : ℕ → J → ℝ}
    (h : ∀ i, Common (fun t => u t i) (fun t => v t i)) :
    Common (fun t => ∑ i, u t i) (fun t => ∑ i, v t i) := by
  choose z s r using h
  exact ⟨∑ i, z i,tendsto_finsetSum _ (fun i _ => s i),tendsto_finsetSum _ (fun i _ => r i)⟩

theorem prod {J : Type*} [Fintype J] {u v : ℕ → J → ℝ}
    (h : ∀ i, Common (fun t => u t i) (fun t => v t i)) :
    Common (fun t => ∏ i, u t i) (fun t => ∏ i, v t i) := by
  choose z s r using h
  exact ⟨∏ i, z i,tendsto_finsetProd _ (fun i _ => s i),tendsto_finsetProd _ (fun i _ => r i)⟩

theorem retry {p : ℝ} (low : 1/4 ≤ p) (hi : p ≤ 1) (pa : Tendsto a atTop (nhds p))
    (h : Common a b) (g : Common d e) :
    Common (fun t => Samples.restart (a t) (d t) t)
      (fun t => Samples.restart (b t) (e t) t) := by
  obtain ⟨_,u,v⟩ := g
  exact ⟨_,Report.restart_varies low hi pa u,Report.restart_varies low hi (h.shared pa) v⟩

end Common

structure Run (A : Type*) where
  out : Kernel A
  charge : ℕ → ℝ

variable {A B : Type*} {P Q : A → Prop} {R : B → Prop} {a b : Run A}
  {f g : A → Run B} {E : Kernel A} {s paid : ℕ → ℝ}

instance : Inhabited (Run A) := ⟨⟨fun _ _ => 0,fun _ => 0⟩⟩

def Run.done (a : Run A) (t : ℕ) := a.out t (fun _ => 1)
def Run.add (a : Run A) (c : ℝ) : Run A := ⟨a.out,fun t => c+a.charge t⟩
def Run.bind (a : Run A) (f : A → Run B) : Run B :=
  ⟨thenDraw a.out (fun i => (f i).out),fun t => a.charge t + a.out t (fun i => (f i).charge t)⟩
def Run.retry (a : Run A) : Run A :=
  ⟨Outputs.retry a.done a.out,fun t => Samples.restart (a.done t) (a.charge t) t⟩
def fixed (μ : (A → ℝ) → ℝ) (c : ℝ) : Run A := ⟨fun _ => μ,fun _ => c⟩
def point (x : A) (c : ℝ) : Run A := fixed (fun u => u x) c

theorem done_eq (h : Law P s E) (paid : ℕ → ℝ) : (Run.mk E paid).done = s := by
  funext t
  exact ((h t).1.constant 1).trans (mul_one _)

structure Same (P : A → Prop) (a b : Run A) : Prop where
  left : Law P a.done a.out
  right : Law P b.done b.out
  fees : Common a.charge b.charge
  tests : ∀ u, Common (fun t => a.out t u) (fun t => b.out t u)
  nn : ∀ t, 0 ≤ b.charge t

theorem Same.weaken (h : Same P a b) (le : ∀ x, P x → Q x) : Same Q a b :=
  ⟨h.left.weaken _ le,h.right.weaken _ le,h.fees,h.tests,h.nn⟩

theorem Same.add (h : Same P a b) {c : ℝ} (pos : 0 ≤ c) :
    Same P (a.add c) (b.add c) :=
  ⟨h.left,h.right,(Common.const c).add h.fees,h.tests,fun t => add_nonneg pos (h.nn t)⟩

theorem static {μ : (A → ℝ) → ℝ} {p c : ℝ} (h : Moment P p μ) (hi : p ≤ 1) (pos : 0 ≤ c) :
    Same P (fixed μ c) (fixed μ c) := by
  have law : Law P (fun _ => p) (fixed μ c).out := fixed_law h hi
  have eq : (fixed μ c).done = fun _ => p := done_eq law _
  exact ⟨eq.symm ▸ law,eq.symm ▸ law,Common.const _,fun _ => Common.const _,fun _ => pos⟩

theorem single {x : A} {c : ℝ} (ok : P x) (pos : 0 ≤ c) :
    Same P (point x c) (point x c) :=
  static (Moment.point ok) le_rfl pos

theorem Same.done (h : Same P a b) : Common a.done b.done := h.tests (fun _ => 1)

theorem Same.retry (h : Same P a b) {p : ℝ}
    (low : 1/4 ≤ p) (hi : p ≤ 1) (ends : Tendsto a.done atTop (nhds p)) :
    Same P a.retry b.retry :=
  ⟨Law.retry h.left,Law.retry h.right,
    h.done.retry low hi ends h.fees,fun u => h.done.retry low hi ends (h.tests u),
    fun t => Samples.restart_nonneg (h.right t).2 (h.nn t) t⟩

theorem Same.apply [Finite A] (h : Same P a b) {u v : ℕ → A → ℝ}
    (both : ∀ i, P i → Common (fun t => u t i) (fun t => v t i)) :
    Common (fun t => a.out t (u t)) (fun t => b.out t (v t)) := by
  classical
  let _ := Fintype.ofFinite A
  simp_rw [fun t => (h.left t).1.expand (u t),fun t => (h.right t).1.expand (v t)]
  apply Common.sum
  intro i
  by_cases ok : P i
  · exact (both i ok).mul (h.tests _)
  have miss (t : ℕ) {y : Run A} (valid : Law P y.done y.out) :
      mass (y.out t) i = 0 :=
    le_antisymm (le_of_not_gt fun pos => ok ((valid t).1.supported pos)) ((valid t).1.nonneg i)
  simp only [fun t => miss t h.left,fun t => miss t h.right,mul_zero]
  exact Common.const _

theorem Same.bind [Finite A] (h : Same P a b)
    (out : ∀ i, P i → Same R (f i) (g i)) :
    Same R (a.bind f) (b.bind g) := by
  refine ⟨h.left.bind (r:=fun i => (f i).done) (F:=fun i => (f i).out)
      (fun i hi => (out i hi).left),
    h.right.bind (r:=fun i => (g i).done) (F:=fun i => (g i).out)
      (fun i hi => (out i hi).right),?_,?_,?_⟩
  · exact h.fees.add (h.apply (u:=fun t i => (f i).charge t) (v:=fun t i => (g i).charge t)
      (fun i hi => (out i hi).fees))
  · intro test
    exact h.apply (u:=fun t i => (f i).out t test) (v:=fun t i => (g i).out t test)
      (fun i hi => (out i hi).tests test)
  intro t
  exact add_nonneg (h.nn t) (cut_nonnegative (h.right t).1 (fun i hi => (out i hi).nn t))

section Product
variable {J : Type*} [Fintype J] [Fintype A]
  {valid : J → A → Prop} {kids kids' : J → Run A}

def parallel (kids : J → Run A) (pack : (J → A) → B) : Run B :=
  ⟨together (fun j => (kids j).out) pack,fun t => ∑ j, (kids j).charge t⟩

theorem parallel_law (laws : ∀ j, Law (valid j) (kids j).done (kids j).out)
    (pack : (J → A) → B) :
    Law (tuples valid pack) (parallel kids pack).done (parallel kids pack).out := by
  have law : Law (tuples valid pack) (fun t => ∏ j, (kids j).done t) (parallel kids pack).out := by
    intro t
    obtain ⟨h,hi,_⟩ := product_law (fun j => (laws j t).1) (fun j => (laws j t).2)
    exact ⟨image_law h pack,hi⟩
  rw [show (parallel kids pack).done = _ from done_eq law _]
  exact law

theorem common_parallel (h : ∀ j, Same (valid j) (kids j) (kids' j)) (pack : (J → A) → B) :
    Same (tuples valid pack) (parallel kids pack) (parallel kids' pack) := by
  classical
  refine ⟨parallel_law (fun j => (h j).left) pack,parallel_law (fun j => (h j).right) pack,
    ?_,?_,fun t => sum_nonneg (fun j _ => (h j).nn t)⟩
  · exact Common.sum (u:=fun t j => (kids j).charge t) (v:=fun t j => (kids' j).charge t)
      (fun j => (h j).fees)
  intro u
  unfold parallel together product
  dsimp only
  apply Common.sum
  intro z
  apply (Common.const (u (pack z))).mul
  apply Common.prod
  exact fun j => (h j).tests _

end Product

theorem Same.finishes [Finite A] (h : Same P a b) {B : ℝ} (old : Finishes Q a.out a.charge B) :
    Finishes P b.out b.charge B := by
  obtain ⟨⟨q,law,lim⟩,⟨μ,_,tests⟩,c,work,cap⟩ := old
  have eq : a.done = q := done_eq law _
  have ends : Tendsto b.done atTop (nhds 1) := h.done.shared (eq.symm ▸ lim)
  have settled : Settles b.out := fun u => ⟨_,(h.tests u).shared (tests u)⟩
  exact ⟨⟨b.done,h.right,ends⟩,settled.limit h.right ends,c,h.fees.shared work,cap⟩

end ModularGame.Cutoff
