import ModularGame.Outputs.Core

/-!
# Limits of distributions on finite output sets

A sequence of unsuccessful attempts may time out. We do not identify
the space of all such histories with a finite type. Only the space
of outputs needs to be finite.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

variable {A : Type*} {P : A → Prop} {s : ℕ → ℝ} {E : Kernel A}
  {p : ℝ} {μ : (A → ℝ) → ℝ}

theorem finite_weights [Fintype A] {v : A → ℝ} (nn : ∀ a, 0 ≤ v a)
    (legal : ∀ a, 0 < v a → P a) :
    Moment P (∑ a, v a) (fun u => ∑ a, u a*v a) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c
    rw [← mul_sum,mul_comm]
  · intro u w h
    apply sum_le_sum
    intro a _
    rcases (nn a).eq_or_lt with he|ha
    · simp [← he]
    exact mul_le_mul_of_nonneg_right (h a (legal a ha)) ha.le
  · intro u w
    simp only [add_mul,sum_add_distrib]
  · intro c u
    simp only [mul_assoc,mul_sum]
  intro u w h
  apply tendsto_finsetSum
  intro a _
  rcases (nn a).eq_or_lt with he|ha
  · simp only [← he,mul_zero]
    exact tendsto_const_nhds
  exact (h a (legal a ha)).mul_const _

theorem Grows.settles [Finite A] (up : Grows E) (law : Law P s E) : Settles E := by
  classical
  let _ := Fintype.ofFinite A
  have converge (a : A) : ∃ c, Tendsto (fun t => mass (E t) a) atTop (nhds c) := by
    refine ⟨_,tendsto_atTop_ciSup ?_ ?_⟩
    · exact up (fun b => if b = a then 1 else 0) (by intro b; split <;> norm_num)
    refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (cut_upper (law t).1 (u:=fun b => if b = a then 1 else 0)
      (by intros; split <;> norm_num)).trans (law t).2
  choose v h using converge
  intro u
  refine ⟨∑ a, u a*v a,?_⟩
  simp_rw [fun t => (law t).1.expand u]
  exact tendsto_finsetSum _ (fun a _ => (h a).const_mul _)

theorem Settles.limit [Finite A] (settled : Settles E) (law : Law P s E)
    (ends : Tendsto s atTop (nhds p)) :
    ∃ μ, Moment P p μ ∧ ∀ u, Tendsto (fun t => E t u) atTop (nhds (μ u)) := by
  classical
  let _ := Fintype.ofFinite A
  have converge (a : A) : ∃ c, Tendsto (fun t => mass (E t) a) atTop (nhds c) :=
    settled (fun b => if b = a then 1 else 0)
  choose v h using converge
  have nn (a : A) : 0 ≤ v a :=
    ge_of_tendsto (h a) (Eventually.of_forall fun t => (law t).1.nonneg a)
  have legal (a : A) (pos : 0 < v a) : P a := by
    obtain ⟨t,ht⟩ := ((h a).eventually (lt_mem_nhds pos)).exists
    exact (law t).1.supported ht
  have sum : (∑ a, v a) = p := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ (fun a _ => h a)) ?_
    simpa only [fun t => (law t).1.total] using ends
  have ok := finite_weights nn legal
  rw [sum] at ok
  refine ⟨_,ok,?_⟩
  intro u
  simp_rw [fun t => (law t).1.expand u]
  exact tendsto_finsetSum _ (fun a _ => (h a).const_mul _)

def retry (s : ℕ → ℝ) (E : Kernel A) : Kernel A :=
  fun t u => Samples.restart (s t) (E t u) t

theorem Law.retry (law : Law P s E) :
    Law P (fun t => Samples.restart (s t) (s t) t) (retry s E) :=
  fun t => cut_restart (law t).2 (law t).1 le_rfl t

theorem Settles.retry (settled : Settles E) (ends : Tendsto s atTop (nhds p))
    (low : 1/4 ≤ p) (hi : p ≤ 1) : Settles (retry s E) := by
  intro u
  obtain ⟨v,h⟩ := settled u
  exact ⟨v/p,Report.restart_varies low hi ends h⟩

end ModularGame.Outputs
