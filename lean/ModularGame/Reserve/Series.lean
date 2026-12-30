import ModularGame.Reserve.Return

/-!
# Composition at a recursive node

At a subgroup node a report gives an upper bound on expected charges
and a lower bound on success. A family of calls is scheduled before
using their answers. A common cutoff limits outer retries. We allow
arbitrary dependence among the outcomes, and the proof uses the union
bound for unfinished calls. All members of the family may be run, even
if an earlier call times out.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Support Samples

variable {A J : Type*} [Fintype J] {P : A → Prop} {p b : ℝ} {μ : (A → ℝ) → ℝ}
  {a : A → Report} {r : J → Report} {t : ℕ}

def failures (r : J → Report) (t : ℕ) := ∑ j, (1-(r j).done t)

/-- The union bound, stated directly for a joint distribution on returns. -/
theorem failed_calls (law : Moment P 1 μ) (finished : J → A → Prop)
    (bound : ∀ j, (r j).done t ≤ μ (fun x => flag (finished j x))) :
    1-failures r t ≤ μ (fun x => flag (∀ j, finished j x)) := by
  let e (j : J) (x : A) := flag (¬finished j x)
  let f (x : A) := flag (∀ j, finished j x)
  have miss (j : J) : μ (e j) ≤ 1 - (r j).done t := by
    have eq : μ (e j) + μ (fun x => flag (finished j x)) = 1 := by
      rw [← law.plus]
      have h : (fun x => e j x + flag (finished j x)) = fun _ => 1 := by
        funext x
        by_cases hit : finished j x <;> simp [e,flag,hit]
      rw [h,law.constant,one_mul]
    linarith only [eq,bound j]
  have cover : μ (fun _ => 1) ≤ μ (fun x => f x + ∑ j, e j x) := by
    refine law.mono fun x _ => ?_
    have nn (j : J) (_ : j ∈ univ) : 0 ≤ e j x := flag_nn _
    by_cases ok : ∀ j, finished j x
    · have h : f x = 1 := flag_of ok
      rw [h]
      exact le_add_of_nonneg_right (sum_nonneg nn)
    push Not at ok
    obtain ⟨j,bad⟩ := ok
    have le := single_le_sum nn (mem_univ j)
    rw [show e j x = 1 from flag_of bad] at le
    exact le.trans (le_add_of_nonneg_left (flag_nn _))
  rw [law.constant,one_mul,law.plus,law.sum_in univ e] at cover
  exact sub_le_iff_le_add.mpr (cover.trans (add_le_add le_rfl (sum_le_sum (fun j _ => miss j))))

def familyReport (r : J → Report) (b : ℝ) : Report :=
  ⟨(∑ j, (r j).pay)+b,1,fun t => (∑ j, (r j).cost t)+b,
    fun t => max 0 (1-failures r t-(1/2:ℝ)^t)⟩

theorem family_limits (kids : ∀ j, (r j).Limits ∧ (r j).chance = 1) :
    (familyReport r b).Limits := by
  refine ⟨(tendsto_finsetSum univ (fun j _ => (kids j).1.1)).add_const _,?_⟩
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have each (j : J) : Tendsto (fun t => 1-(r j).done t) atTop (nhds 0) := by
    simpa only [(kids j).2,sub_self] using (kids j).1.2.const_sub 1
  have none : Tendsto (failures r) atTop (nhds 0) := by
    unfold failures
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun j _ => each j)
  simpa only [familyReport,sub_zero,max_eq_right zero_le_one] using
    (tendsto_const_nhds (x:=(0:ℝ))).max ((none.const_sub 1).sub decay)

theorem family_dominates (law : Moment P p μ) (cap : p ≤ 1) (low : 1-failures r t ≤ p)
    (nn : 0 ≤ b) (uniform : ∀ x, P x → Uniform (a x) b) :
    (∑ j, (r j).cost t) + μ (fun x => (a x).cost t) ≤ (familyReport r b).cost t ∧
    (familyReport r b).done t ≤ μ (fun x => (a x).done t) := by
  have pay : μ (fun x => (a x).cost t) ≤ μ (fun _ => b) :=
    law.mono fun x hx => (uniform x hx t).1
  have pos : μ (fun _ => 0) ≤ μ (fun _ => 1-(1/2:ℝ)^t) := by
    apply law.mono
    exact fun _ _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have done : μ (fun _ => 1-(1/2:ℝ)^t) ≤ μ (fun x => (a x).done t) :=
    law.mono fun x hx => (uniform x hx t).2
  rw [law.constant] at pay done
  rw [law.constant,law.constant,mul_zero] at pos
  have power := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ (1/2:ℝ)^t by positivity)
  exact ⟨add_le_add le_rfl (pay.trans (mul_le_of_le_one_left nn cap)),max_le (pos.trans done)
    (le_trans (b := p * (1-(1/2:ℝ)^t)) (by linarith only [low,power]) done)⟩

end ModularGame.Reserve
