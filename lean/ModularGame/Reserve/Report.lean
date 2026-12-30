import ModularGame.Reserve.Arrival

/-!
# Expected charges and success probabilities under truncation

The parameter t limits retries in the outer recurrences. Individual
trade samplers use their accepted law and mean charge, justified
by separate limits. In particular
the cost and success probability of a fresh attempt can both depend
on t. The diagonal limit below accommodates that dependence.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Support Samples

structure Report where
  pay : ℝ
  chance : ℝ
  cost : ℕ → ℝ
  done : ℕ → ℝ

namespace Report

def Limits (b : Report) :=
  Tendsto b.cost atTop (nhds b.pay) ∧ Tendsto b.done atTop (nhds b.chance)

def fixed (p c : ℝ) : Report := ⟨c,p,fun _ => c,fun _ => p⟩

theorem fixed_limits (p c : ℝ) : (fixed p c).Limits :=
  ⟨tendsto_const_nhds,tendsto_const_nhds⟩

def add (c : ℝ) (b : Report) : Report := ⟨c+b.pay,b.chance,fun t => c+b.cost t,b.done⟩

theorem Limits.add {b : Report} (h : b.Limits) (c : ℝ) : (b.add c).Limits :=
  ⟨h.1.const_add c,h.2⟩

def mix {A : Type*} (K : (A → ℝ) → ℝ) (f : A → Report) : Report :=
  ⟨K (fun a => (f a).pay), K (fun a => (f a).chance),
   fun t => K (fun a => (f a).cost t), fun t => K (fun a => (f a).done t)⟩

variable {A : Type*} {P : A → Prop} {p : ℝ} {K : (A → ℝ) → ℝ} {f : A → Report}

theorem mix_limits (h : Moment P p K) (all : ∀ a, P a → (f a).Limits) :
    (mix K f).Limits :=
  ⟨h.tends (u:=fun t a => (f a).cost t) (v:=fun a => (f a).pay) (fun a ha => (all a ha).1),
   h.tends (u:=fun t a => (f a).done t) (v:=fun a => (f a).chance) (fun a ha => (all a ha).2)⟩

theorem mix_cost {c : ℝ} (h : Moment P p K) (all : ∀ a, P a → (f a).pay ≤ c) :
    (mix K f).pay ≤ p*c :=
  (h.mono (v:=fun _ => c) all).trans_eq (h.constant c)

theorem mix_chance (h : Moment P p K) (all : ∀ a, P a → (f a).chance = 1) :
    (mix K f).chance = p :=
  (equal_on h (u:=fun a => (f a).chance) (v:=fun _ => 1) all).trans
    ((h.constant _).trans (mul_one p))

def retry (b : Report) : Report :=
  ⟨b.pay/b.chance,1,fun t => restart (b.done t) (b.cost t) t,
    fun t => restart (b.done t) (b.done t) t⟩

theorem restart_varies {p c : ℝ} {a b : ℕ → ℝ} (low : 1/4 ≤ p) (high : p ≤ 1)
    (pa : Tendsto a atTop (nhds p)) (cb : Tendsto b atTop (nhds c)) :
    Tendsto (fun t => restart (a t) (b t) t) atTop (nhds (c/p)) := by
  have pos : 0 < p := by linarith
  have large := pa.eventually (lt_mem_nhds (show (1:ℝ)/8 < p by linarith))
  have small := pa.eventually (gt_mem_nhds (show p < (15:ℝ)/8 by linarith))
  have decay : Tendsto (fun t => (1-a t)^t) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num))
    filter_upwards [large,small] with t lo hi
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub decay).mul (cb.div pa pos.ne')
  simp only [sub_zero,one_mul] at lim
  apply lim.congr'
  filter_upwards [large] with t lo
  exact (restart_eq (by linarith : 0 < a t) (b t) t).symm

theorem Limits.retry {b : Report} (h : b.Limits) (low : 1/4 ≤ b.chance)
    (high : b.chance ≤ 1) : b.retry.Limits := by
  refine ⟨restart_varies low high h.2 h.1,?_⟩
  have pos : 0 < b.chance := by linarith
  simpa only [Report.retry,div_self pos.ne'] using restart_varies low high h.2 h.2

theorem retry_cost {b : Report} {c : ℝ} (low : 1/4 ≤ b.chance) (cap : b.pay ≤ c)
    (nn : 0 ≤ c) : b.retry.pay ≤ 4*c := by
  apply (div_le_iff₀ (by linarith : 0 < b.chance)).mpr
  linarith only [cap,mul_le_mul_of_nonneg_left low nn]

end Report
end ModularGame.Reserve
