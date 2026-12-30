import ModularGame.Operational.Partial.Joint

/-!
# Adaptive retries of a full dense stage

A failed trial is discarded, including the pool. The trial cost
is an unconditional expectation for the current matching. No
independence between this cost and the successor is required.
The rate and continuation use the actual greedy scan, with the
integer size test after realization. The filtered rate enters only
in the proof of the stage bound.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support
open Samples Scale

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G}
  {w : ℕ} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}

def Stage (x : I → G) (M : Matching I G) (w : ℕ) (p b : ℝ)
    (K : (Matching I G → ℝ) → ℝ) :=
  let m := M.holes.card
  let Q := Fintype.card G/m
  ∃ (Z : Finset I) (eval : Law I G) (c : ℝ) (policy : ∀ T, Policy x T Q (time w)),
    Z.image x = univ.image x ∧ Set.InjOn x ↑Z ∧ Acquisition x Z m M (m/4) eval c ∧
    p = eval (Operational.Early.rate x w Q 1 policy) ∧ b = c + eval (work x w Q) ∧
    K = Operational.Early.output x w Q 1 policy eval

theorem stage_exists (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (range : Dense (Fintype.card G) M.holes.card (support x) w) :
    ∃ p b K, Stage x M w p b K := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  let Q := Fintype.card G/M.holes.card
  let policy (T : Finset I) := Classical.choice (policy_exists x T Q (time w))
  obtain ⟨Z,eval,c,eq,inj,run,_⟩ := dense_trial ok size range policy
  exact ⟨_,_,_,Z,eval,c,policy,eq,inj,run,rfl,rfl,rfl⟩

structure Contract (x : I → G) (M : Matching I G) (w : ℕ) (p b : ℝ)
    (K : (Matching I G → ℝ) → ℝ) : Prop where
  positive : 0 < p
  upper : p ≤ 1
  price : b/p * support x ≤ 304*(Fintype.card G:ℝ)^2*w
  rule : Moment (Progress x M.holes.card w) p K

theorem Stage.contract (s : Stage x M w p b K)
    (size : Fintype.card I = Fintype.card G)
    (r : Dense (Fintype.card G) M.holes.card (support x) w) :
    Contract x M w p b K := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  obtain ⟨Z,eval,c,policy,eq,inj,run,rfl,rfl,rfl⟩ := s
  have card : Z.card = support x := (card_image_of_injOn inj).symm.trans (congrArg Finset.card eq)
  have many : Fintype.card G/M.holes.card * 1 ≤ 1*Z.card := by
    rw [mul_one,one_mul,card]
    exact r.size
  have pos : 0 < Z.card := by rw [card]; have := r.many; have := r.mp; omega
  obtain ⟨low,high,price⟩ := Operational.Early.retry run size r.range
    (Hierarchy.injective_iff.mp inj) many pos (R:=1) r.range.mp policy
  rw [card] at price
  exact ⟨(by norm_num : (0:ℝ) < 1/8).trans_le low,high,price,
    (Operational.Early.output_law run 1 policy).weaken (fun _ h => h.progress r)⟩

omit [DecidableEq I] in
theorem Contract.limit (a : Contract x M w p b K) (B : ℝ)
    {cost : Matching I G → ℕ → ℝ} {c : Matching I G → ℝ}
    (child : ∀ N, Progress x M.holes.card w N → Tendsto (cost N) atTop (nhds (c N))) :
    Tendsto (fun t => restart p (B + K (fun N => cost N t)) t) atTop
      (nhds ((B+K c)/p)) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr a.upper)
    (show 1-p < 1 by linarith only [a.positive])
  have progression := a.rule.tends (u:=fun t N => cost N t) (v:=c) child
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub decay).mul
    ((progression.const_add B).div_const p)
  rw [tendsto_congr (fun t => restart_eq a.positive (B+K (fun N => cost N t)) t)]
  simpa only [sub_zero,one_mul] using lim

omit [DecidableEq I] in
theorem Contract.finishes (a : Contract x M w p b K)
    {done : Matching I G → ℕ → ℝ}
    (child : ∀ N, Progress x M.holes.card w N → Tendsto (done N) atTop (nhds 1)) :
    Tendsto (fun t => restart p (K (fun N => done N t)) t) atTop (nhds 1) := by
  simpa only [zero_add,a.rule.constant,mul_one,div_self a.positive.ne'] using
    a.limit 0 (cost:=done) (c:=fun _ => 1) child

end ModularGame.Support
