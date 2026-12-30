import ModularGame.Operational.Partial.Within

/-!
# Synchronizing all exchange and walk retry cutoffs

This supplement proves the same limits for the actual experiment
where every exchange is interrupted at the same cap as the number
of batch trials. The continuation payoff may vary with that cap.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Samples Scale Support

theorem limit_retry {p c : ℝ} {a b : ℕ → ℝ} (low : 1/8 ≤ p) (hi : ∀ t, a t ≤ 1)
    (pa : Tendsto a atTop (nhds p)) (cb : Tendsto b atTop (nhds c)) :
    Tendsto (fun t => restart (a t) (b t) t) atTop (nhds (c/p)) := by
  have pos : 0 < p := by linarith
  have large := pa.eventually (lt_mem_nhds (show (1:ℝ)/16 < p by linarith))
  have decay : Tendsto (fun t => (1-a t)^t) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => pow_nonneg (sub_nonneg.mpr (hi t)) t) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num))
    filter_upwards [large] with t lo
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hi t)) (by linarith) _
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub decay).mul (cb.div pa pos.ne')
  simp only [sub_zero,one_mul] at lim
  apply lim.congr'
  filter_upwards [large] with t lo
  exact (restart_eq (by linarith : 0 < a t) (b t) t).symm

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d w Q R : ℕ} {eval : Law I G} {c : ℝ} {cost : ℕ → ℝ} {sample : Tests I G}

theorem stop_limit (tree : Sampling x Z m M X d eval c)
    (run : Truncated x Z m M X d eval c sample cost)
    (R : ℕ) (policy : ∀ T, Policy x T Q (time w)) :
    Tendsto (stop sample R policy) atTop (nhds (eval (rate x w Q R policy))) := by
  have total : Tendsto (sample (fun _ _ => 1)) atTop (nhds 1) := by
    simpa only [tree.const] using run.tends.1 (fun _ _ => 1)
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub total).add (run.tends.1 (rate x w Q R policy))
  simp only [sub_self,zero_add] at lim
  exact lim

theorem common_limit (tree : Sampling x Z m M X d eval c)
    (run : Truncated x Z m M X d eval c sample cost) (mp : 0 < m)
    (policy : ∀ T, Policy x T Q (time w)) (low : 1/8 ≤ eval (rate x w Q R policy))
    {u : ℕ → Matching I G → ℝ} {v : Matching I G → ℝ}
    (lim : ∀ N, Reached x m w Q R N → Tendsto (fun t => u t N) atTop (nhds (v N))) :
    Tendsto (fun t => restart (stop sample R policy t) (passed sample R policy t (u t)) t)
      atTop (nhds (output x w Q R policy eval v / eval (rate x w Q R policy))) :=
  limit_retry low (fun t => (attempt_law run mp R policy t).2.2)
    (stop_limit tree run R policy) (passed_limit run policy lim)

theorem common_cost (tree : Sampling x Z m M X d eval c)
    (run : Truncated x Z m M X d eval c sample cost) (mp : 0 < m)
    (policy : ∀ T, Policy x T Q (time w)) (low : 1/8 ≤ eval (rate x w Q R policy))
    {u : ℕ → Matching I G → ℝ} {v : Matching I G → ℝ}
    (lim : ∀ N, Reached x m w Q R N → Tendsto (fun t => u t N) atTop (nhds (v N))) :
    Tendsto (fun t => restart (stop sample R policy t)
        (bill x w Q sample cost t + passed sample R policy t (u t)) t)
      atTop (nhds ((c + eval (work x w Q) + output x w Q R policy eval v) /
        eval (rate x w Q R policy))) :=
  limit_retry low (fun t => (attempt_law run mp R policy t).2.2)
    (stop_limit tree run R policy) ((run.tends.2.add (run.tends.1 (work x w Q))).add
      (passed_limit run policy lim))

end ModularGame.Operational.Early
