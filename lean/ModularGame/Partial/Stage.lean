import ModularGame.Operational.Partial.Joint
import ModularGame.Partial.Range

/-!
# A stage with a prescribed stopping point
The rate and continuation use the actual greedy scan, with the
integer size test after realization. The filtered rate enters only
in the proof of the stage bound.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Partial
open Support Samples Scale

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m w F L R : ℕ} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}

structure Progress (x : I → G) (m w L R : ℕ) (N : Matching I G) : Prop where
  ok : N.Valid x
  floor : R ≤ N.holes.card
  less : N.holes.card < m
  gain : m-R ≤ Support.factor w * L * (m-N.holes.card)

def Stage (x : I → G) (Z : Finset I) (M : Matching I G) (w F R : ℕ)
    (p b : ℝ) (K : (Matching I G → ℝ) → ℝ) :=
  let m := M.holes.card
  let Q := packets (Fintype.card G) m Z.card F
  ∃ (eval : Law I G) (c : ℝ) (policy : ∀ T, Policy x T Q (time w)),
    Acquisition x Z m M (m/4) eval c ∧
    p = eval (Operational.Early.rate x w Q R policy) ∧ b = c + eval (work x w Q) ∧
    K = Operational.Early.output x w Q R policy eval

theorem stage_exists (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (a : Window (Fintype.card G) M.holes.card Z.card w F L R) :
    ∃ p b K, Stage x Z M w F R p b K := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  let Q := packets (Fintype.card G) M.holes.card Z.card F
  let policy (T : Finset I) := Classical.choice (policy_exists x T Q (time w))
  obtain ⟨eval,c,run⟩ := acquire ok size (Z:=Z) a.many
    (Nat.div_le_self _ 4) a.big a.lo a.long
  exact ⟨_,_,_,eval,c,policy,run,rfl,rfl,rfl⟩

structure Contract (x : I → G) (m S w L R : ℕ) (p b : ℝ)
    (K : (Matching I G → ℝ) → ℝ) : Prop where
  positive : 0 < p
  upper : p ≤ 1
  price : b/p * S ≤ 304*(Fintype.card G:ℝ)^2*w
  rule : Moment (Progress x m w L R) p K

theorem Stage.contract (s : Stage x Z M w F R p b K)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F)
    (a : Window (Fintype.card G) M.holes.card Z.card w F L R) :
    Contract x M.holes.card Z.card w L R p b K := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  obtain ⟨eval,c,policy,run,rfl,rfl,rfl⟩ := s
  obtain ⟨low,high,price⟩ := Operational.Early.retry run size a.range
    cap a.packet_cap a.sp a.active.le policy
  refine ⟨(by norm_num : (0:ℝ) < 1/8).trans_le low,high,price,?_⟩
  apply (Operational.Early.output_law run R policy).weaken
  intro N h
  have gain := a.gain h.gain
  have pos := Nat.pos_of_mul_pos_left ((Nat.sub_pos_of_lt a.active).trans_le gain)
  exact ⟨h.ok,h.floor,by omega,gain⟩

variable {S : ℕ}
omit [DecidableEq I] [Fintype I] in
theorem Contract.limit (a : Contract x m S w L R p b K) (B : ℝ)
    {cost : Matching I G → ℕ → ℝ} {c : Matching I G → ℝ}
    (child : ∀ N, Progress x m w L R N → Tendsto (cost N) atTop (nhds (c N))) :
    Tendsto (fun t => restart p (B + K (fun N => cost N t)) t) atTop
      (nhds ((B+K c)/p)) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr a.upper)
    (show 1-p < 1 by linarith only [a.positive])
  have progression := a.rule.tends (u:=fun t N => cost N t) (v:=c) child
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub decay).mul
    ((progression.const_add B).div_const p)
  rw [tendsto_congr (fun t => restart_eq a.positive (B+K (fun N => cost N t)) t)]
  simpa only [sub_zero,one_mul] using lim

omit [DecidableEq I] [Fintype I] in
theorem Contract.finishes (a : Contract x m S w L R p b K)
    {done : Matching I G → ℕ → ℝ}
    (child : ∀ N, Progress x m w L R N → Tendsto (done N) atTop (nhds 1)) :
    Tendsto (fun t => restart p (K (fun N => done N t)) t) atTop (nhds 1) := by
  simpa only [zero_add,a.rule.constant,mul_one,div_self a.positive.ne'] using
    a.limit 0 (cost:=done) (c:=fun _ => 1) child

end ModularGame.Partial
