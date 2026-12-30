import ModularGame.Operational.Partial.Increasing
import ModularGame.Outputs.Dense
import ModularGame.Outputs.Converge

/-!
# A single cutoff for the partial and dense-support processes

The synchronized processes stop on the first timeout, including
an interruption inside any acquisition attempt. They retain the
same limiting output law and expected charge as the corresponding
processes that use the exact exchange law. See `partial_capped`
and `dense_capped` at the end of this file.
-/

/-!
# A finite approximation of one walk stage

The constructor includes the sampled trades and their common
cutoff, the operational walk policy and the exact payment rule.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Samples Scale Support

structure Response (I G : Type*) where
  exit : ℕ → ℝ
  ready : ℕ → ℝ
  fee : ℕ → ℝ
  pass : ℕ → (Matching I G → ℝ) → ℝ

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m w Q R : ℕ} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
  {U : Response I G}

def unit (sample : Tests I G) (cost : ℕ → ℝ) (R : ℕ)
    (policy : ∀ T, Policy x T Q (time w)) : Response I G :=
  ⟨stop sample R policy,sample (rate x w Q R policy),bill x w Q sample cost,
    passed sample R policy⟩

def Actual (x : I → G) (Z : Finset I) (M : Matching I G) (w Q R : ℕ)
    (p b : ℝ) (K : (Matching I G → ℝ) → ℝ) (U : Response I G) :=
  ∃ (a : Law I G) (c : ℝ) (policy : ∀ T, Policy x T Q (time w)), ∃ sample cost,
    let m := M.holes.card
    Acquisition x Z m M (m/4) a c ∧ Truncated x Z m M ∅ (m/4) a c sample cost ∧
    p = a (rate x w Q R policy) ∧ b = c + a (work x w Q) ∧
    K = output x w Q R policy a ∧ U = unit sample cost R policy

structure Sound (P : Matching I G → Prop) (p b : ℝ)
    (K : (Matching I G → ℝ) → ℝ) (U : Response I G) : Prop where
  low : 1/8 ≤ p
  law : ∀ t, Moment (fun N => P N ∧ 0 < Support.mass K N) (U.ready t) (U.pass t)
  upper : ∀ t, U.ready t ≤ U.exit t
  cap : ∀ t, U.exit t ≤ 1
  leaves : Tendsto U.exit atTop (nhds p)
  charge : Tendsto U.fee atTop (nhds b)
  varies : ∀ {u : ℕ → Matching I G → ℝ} {v : Matching I G → ℝ},
    (∀ N, P N → Tendsto (fun t => u t N) atTop (nhds (v N))) →
      Tendsto (fun t => U.pass t (u t)) atTop (nhds (K v))

variable [Fintype I]

theorem Actual.sound (actual : Actual x Z M w Q R p b K U) (low : 1/8 ≤ p)
    (mp : 0 < M.holes.card) {P : Matching I G → Prop}
    (progress : ∀ N, Reached x M.holes.card w Q R N → P N) : Sound P p b K U := by
  let _ := finite_matching I G
  obtain ⟨a,c,policy,sample,fee,run,tr,rfl,rfl,rfl,rfl⟩ := actual
  refine ⟨low,?_,fun t => (attempt_law tr mp R policy t).2.1,
    fun t => (attempt_law tr mp R policy t).2.2,stop_limit run.tree tr R policy,
    tr.tends.2.add (tr.tends.1 (work x w Q)),?_⟩
  · intro t
    have law := (attempt_law tr mp R policy t).1
    exact (Reserve.restrict_positive law).weaken (fun N h =>
      ⟨progress N h.1,passed_positive tr policy t h.2⟩)
  intro u v lim
  exact passed_limit tr policy (u:=u) (v:=v) (fun N h => lim N (progress N h))

end ModularGame.Operational.Early

end

/-!
# Attaching an adaptive continuation to a doubly capped walk stage
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Samples Support

variable {I G A : Type*} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
  {U : Response I G} {P : Matching I G → Prop}
  {child : Matching I G → ℕ → ℝ} {v : Matching I G → ℝ}

def Response.go (U : Response I G) (child : Matching I G → ℕ → ℝ) (t : ℕ) :=
  restart (U.exit t) (U.pass t (fun N => child N t)) t

def Response.pay (U : Response I G) (child : Matching I G → ℕ → ℝ) (t : ℕ) :=
  restart (U.exit t) (U.fee t + U.pass t (fun N => child N t)) t

def Response.submit (U : Response I G) (E : Matching I G → ℕ → (A → ℝ) → ℝ)
    (t : ℕ) (u : A → ℝ) :=
  U.go (fun N t => E N t u) t

theorem Sound.children (h : Sound P p b K U) {Q : A → Prop}
    {E : Matching I G → ℕ → (A → ℝ) → ℝ} (t : ℕ)
    (law : ∀ N, P N → 0 < Support.mass K N → Moment Q (child N t) (E N t) ∧ child N t ≤ 1) :
    Moment Q (U.go child t) (U.submit E t) ∧ U.go child t ≤ 1 := by
  have step := Reserve.cut_compose (h.law t) (d:=fun N=>child N t) (f:=fun N=>E N t)
    (fun N hn => (law N hn.1 hn.2).1)
  have le := Reserve.cut_upper (h.law t) (u:=fun N=>child N t)
    (fun N hn => (law N hn.1 hn.2).2)
  exact Reserve.cut_restart (h.cap t) step (le.trans (h.upper t)) t

theorem Sound.limit_go (h : Sound P p b K U)
    (lim : ∀ N, P N → Tendsto (child N) atTop (nhds (v N))) :
    Tendsto (U.go child) atTop (nhds (K v / p)) :=
  limit_retry h.low h.cap h.leaves (h.varies (u:=fun t N => child N t) (v:=v) lim)

theorem Sound.limit_pay (h : Sound P p b K U)
    (lim : ∀ N, P N → Tendsto (child N) atTop (nhds (v N))) :
    Tendsto (U.pay child) atTop (nhds ((b + K v) / p)) :=
  limit_retry h.low h.cap h.leaves
    (h.charge.add (h.varies (u:=fun t N => child N t) (v:=v) lim))

theorem Sound.finishes (h : Sound P p b K U) (law : Moment P p K)
    (lim : ∀ N, P N → Tendsto (child N) atTop (nhds 1)) :
    Tendsto (U.go child) atTop (nhds 1) := by
  have pos : 0 < p := (by norm_num : (0:ℝ) < 1/8).trans_le h.low
  simpa only [law.constant,mul_one,div_self pos.ne'] using h.limit_go (v:=fun _ => 1) lim

end ModularGame.Operational.Early

end

/-!
# Simulating either early stage with a common cap on all retries
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Samples Scale Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {F L w R : ℕ} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
  {U : Response I G}

theorem partial_realize (stage : Partial.Stage x Z M w F R p b K) :
    ∃ U, Actual x Z M w (Partial.packets (Fintype.card G) M.holes.card Z.card F)
      R p b K U := by
  obtain ⟨eval,c,policy,run,rfl,rfl,rfl⟩ := stage
  obtain ⟨sample,cost,tr⟩ := run.tree.truncated
  exact ⟨_,eval,c,policy,sample,cost,run,tr,rfl,rfl,rfl,rfl⟩

variable [Fintype I]

theorem dense_realize (stage : Support.Stage x M w p b K) :
    ∃ Z : Finset I, Z.image x = univ.image x ∧ Set.InjOn x ↑Z ∧
      ∃ U, Actual x Z M w (Fintype.card G/M.holes.card) 1 p b K U := by
  obtain ⟨Z,eval,c,policy,eq,inj,run,rfl,rfl,rfl⟩ := stage
  obtain ⟨sample,cost,tr⟩ := run.tree.truncated
  exact ⟨Z,eq,inj,_,eval,c,policy,sample,cost,run,tr,rfl,rfl,rfl,rfl⟩

theorem partial_sound (real : Actual x Z M w
    (Partial.packets (Fintype.card G) M.holes.card Z.card F) R p b K U)
    (range : Partial.Window (Fintype.card G) M.holes.card Z.card w F L R)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) :
    Sound (Partial.Progress x M.holes.card w L R) p b K U := by
  refine real.sound ?_ range.range.mp ?_
  · obtain ⟨a,c,policy,sample,fee,run,_,rfl,rfl,rfl,rfl⟩ := real
    exact (retry run size range.range cap range.packet_cap range.sp range.active.le policy).1
  intro N h
  have gain := range.gain h.gain
  have pos := Nat.pos_of_mul_pos_left ((Nat.sub_pos_of_lt range.active).trans_le gain)
  exact ⟨h.ok,h.floor,by omega,gain⟩

theorem dense_sound (real : Actual x Z M w (Fintype.card G / M.holes.card) 1 p b K U)
    (eq : Z.image x = univ.image x) (inj : Set.InjOn x ↑Z)
    (r : Dense (Fintype.card G) M.holes.card (support x) w)
    (size : Fintype.card I = Fintype.card G) :
    Sound (Progress x M.holes.card w) p b K U := by
  refine real.sound ?_ r.range.mp (fun _ h => h.progress r)
  have card : Z.card = support x := (card_image_of_injOn inj).symm.trans (congrArg Finset.card eq)
  have many : Fintype.card G/M.holes.card * 1 ≤ 1*Z.card := by
    rw [mul_one,one_mul,card]
    exact r.size
  have pos : 0 < Z.card := by rw [card]; have := r.many; have := r.mp; omega
  obtain ⟨a,c,policy,sample,fee,run,_,rfl,rfl,rfl,rfl⟩ := real
  exact (retry run size r.range (Hierarchy.injective_iff.mp inj) many pos (R:=1)
    r.range.mp policy).1

end ModularGame.Operational.Early

end

/-!
# An adaptive partial matching with all retries capped

Each exchange inside a walk trial and each whole walk stage stop at
the same cap. If an exchange is interrupted, the run issues no terminal
matching. This refinement preserves both limiting cost and the limiting
output law of the original process.
-/

open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Matching Support Reserve

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {w F L r : ℕ} {c : ℝ} {cost done : ℕ → ℝ}
  {eval : (Matching I G → ℝ) → ℝ} {cut : (Matching I G → ℝ) → ℕ → ℝ}

inductive CappedDelivery (x : I → G) (Z : Finset I) (w F L R : ℕ) :
    Matching I G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) →
    ((Matching I G → ℝ) → ℝ) → ((Matching I G → ℝ) → ℕ → ℝ) → Prop
  | finish {M : Matching I G} (last : M.holes.card = R) :
      CappedDelivery x Z w F L R M 0 (fun _ => 0) (fun _ => 1) (fun u => u M) (fun u _ => u M)
  | first {M : Matching I G} {i : I} {c : G×G → ℝ} {cost done : G×G → ℕ → ℝ}
      {eval : G×G → (Matching I G → ℝ) → ℝ} {cut : G×G → (Matching I G → ℝ) → ℕ → ℝ}
      (active : R < M.holes.card) (early : Partial.Individual (Fintype.card G) M.holes.card Z.card w)
      (two : 1 < M.holes.card) (fresh : i ∉ M.used)
      (children : ∀ j ∈ M.holes.offDiag,
        CappedDelivery x Z w F L R (M.draw x i j) (c j) (cost j) (done j) (eval j) (cut j)) :
      CappedDelivery x Z w F L R M
        ((∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + c j))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + cost j t))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, done j t)/M.holes.offDiag.card)
        (fun u => (∑ j ∈ M.holes.offDiag, eval j u)/M.holes.offDiag.card)
        (fun u t => (∑ j ∈ M.holes.offDiag, cut j u t)/M.holes.offDiag.card)
  | trial {M : Matching I G} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
      {c : Matching I G → ℝ} {cost done : Matching I G → ℕ → ℝ}
      {eval : Matching I G → (Matching I G → ℝ) → ℝ}
      {cut : Matching I G → (Matching I G → ℝ) → ℕ → ℝ}
      (range : Partial.Window (Fintype.card G) M.holes.card Z.card w F L R)
      (stage : Partial.Stage x Z M w F R p b K)
      {U : Response I G}
      (record : Actual x Z M w
        (Partial.packets (Fintype.card G) M.holes.card Z.card F) R p b K U)
      (children : ∀ N, Partial.Progress x M.holes.card w L R N → CappedDelivery x Z w F L R N (c N) (cost N) (done N) (eval N) (cut N)) :
      CappedDelivery x Z w F L R M ((b+K c)/p)
        (U.pay cost)
        (U.go done)
        (fun u => K (fun N => eval N u)/p)
        (fun u => U.go (fun N => cut N u))

omit [Fintype I] in
theorem synchronize (old : Delivery x Z w F L r M c cost done eval cut) :
    ∃ cost' done' cut', CappedDelivery x Z w F L r M c cost' done' eval cut' := by
  classical
  induction old with
  | finish last => exact ⟨_,_,_,.finish last⟩
  | first active early two fresh _ ih =>
    choose! cost' done' cut' valid using ih
    exact ⟨_,_,_,.first active early two fresh valid⟩
  | trial window stage _ ih =>
    choose! cost' done' cut' valid using ih
    obtain ⟨U,act⟩ := partial_realize stage
    exact ⟨_,_,_,.trial window stage act valid⟩

namespace CappedDelivery
variable (run : CappedDelivery x Z w F L r M c cost done eval cut)
include run

omit [Fintype I] in
theorem collapse :
    ∃ cost' done' cut', Delivery x Z w F L r M c cost' done' eval cut' := by
  classical
  induction run with
  | finish last => exact ⟨_,_,_,.finish last⟩
  | first active early two fresh _ ih =>
    choose! cost' done' cut' valid using ih
    exact ⟨_,_,_,.first active early two fresh valid⟩
  | trial window stage _ _ ih =>
    choose! cost' done' cut' valid using ih
    exact ⟨_,_,_,.trial window stage valid⟩

theorem tends (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) :
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) := by
  induction run with
  | finish => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | @first M i c cost done eval cut _ _ two _ _ ih =>
    refine ⟨(tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).1.const_add _)).div_const _,?_⟩
    have lim := (tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).2)).div_const (M.holes.offDiag.card:ℝ)
    simpa only [sum_const,nsmul_eq_mul,mul_one,div_self (pair_count_pos two).ne'] using lim
  | @trial M p b K c cost done eval cut range stage U record _ ih =>
    have h := partial_sound record range size cap
    exact ⟨h.limit_pay (child:=cost) (v:=c) (fun N h => (ih N h).1),
      h.finishes (stage.contract size cap range).rule (child:=done) (fun N h => (ih N h).2)⟩

theorem varies (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F)
    {u : ℕ → Matching I G → ℝ} {v : Matching I G → ℝ}
    (lim : ∀ Q, Tendsto (fun t => u t Q) atTop (nhds (v Q))) :
    Tendsto (fun t => cut (u t) t) atTop (nhds (eval v)) := by
  induction run with
  | finish last => exact lim _
  | @first M _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact (tendsto_finsetSum M.holes.offDiag ih).div_const _
  | @trial M p b K c cost done eval cut range stage U record _ ih =>
    exact (partial_sound record range size cap).limit_go
      (child:=fun N t => cut N (u t) t) (v:=fun N => eval N v) ih

theorem law (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) (t : ℕ) :
    Moment (Partial.Route x Z w F L r M) (done t) (fun u => cut u t) ∧ done t ≤ 1 := by
  induction run with
  | finish last => exact ⟨Moment.point (.finish last),le_rfl⟩
  | @first M i _ _ done _ cut active early two fresh _ ih =>
    have step := Moment.sum (valid:=Partial.Route x Z w F L r M) M.holes.offDiag
      (p:=fun j => done j t) (eval:=fun j u => cut j u t)
      (fun j hj => (ih j hj).1.weaken (fun _ path => .first active early fresh hj path))
    have den := pair_count_pos two
    refine ⟨step.div den.le,(div_le_one den).mpr ?_⟩
    exact (sum_le_sum (fun j hj => (ih j hj).2)).trans_eq (by simp)
  | @trial M p b K c cost done eval cut window stage U record _ ih =>
    have h := partial_sound record window size cap
    exact h.children (child:=done) (E:=fun N t u => cut N u t) t
      (fun N hn pos => ⟨(ih N hn).1.weaken (fun _ path => .trial window stage pos path),
        (ih N hn).2⟩)

end CappedDelivery

end ModularGame.Operational.Early

end

/-!
# The dense-support branch with one cutoff for both retry loops
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Matching Support

abbrev TestsOf (I G : Type*) := ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {w : ℕ}
  {c : ℝ} {cost done paid ready : ℕ → ℝ} {E F : TestsOf I G}

inductive Paired (x : I → G) (w : ℕ) :
    Matching I G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → TestsOf I G →
      (ℕ → ℝ) → (ℕ → ℝ) → TestsOf I G → Prop
  | finish {M : Matching I G} {a b : I ≃ G} {z : ℕ}
      (last : Last (Fintype.card G) M.holes.card (support x) w)
      (complete : Finished M x a b z) :
      Paired x w M z (fun _ => z) (fun _ => 1) (fun _ f => f (a,b))
        (fun _ => z) (fun _ => 1) (fun _ f => f (a,b))
  | first {M : Matching I G} {i : I} {c : G×G → ℝ} {cost done paid ready : G×G → ℕ → ℝ}
      {E F : G×G → TestsOf I G}
      (early : Support.Early (Fintype.card G) M.holes.card (support x) w)
      (two : 1 < M.holes.card) (fresh : i ∉ M.used)
      (children : ∀ j ∈ M.holes.offDiag,
        Paired x w (M.draw x i j) (c j) (cost j) (done j) (E j) (paid j) (ready j) (F j)) :
      Paired x w M
        ((∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + c j))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + cost j t))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, done j t)/M.holes.offDiag.card)
        (fun t f => (∑ j ∈ M.holes.offDiag, E j t f)/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + paid j t))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, ready j t)/M.holes.offDiag.card)
        (fun t f => (∑ j ∈ M.holes.offDiag, F j t f)/M.holes.offDiag.card)
  | trial {M : Matching I G} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
      {c : Matching I G → ℝ} {cost done paid ready : Matching I G → ℕ → ℝ}
      {E F : Matching I G → TestsOf I G}
      (range : Dense (Fintype.card G) M.holes.card (support x) w)
      (stage : Stage x M w p b K)
      {Z : Finset I} (eq : Z.image x = univ.image x) (inj : Set.InjOn x ↑Z)
      {U : Response I G} (record : Actual x Z M w (Fintype.card G/M.holes.card) 1 p b K U)
      (children : ∀ N, Progress x M.holes.card w N →
        Paired x w N (c N) (cost N) (done N) (E N) (paid N) (ready N) (F N)) :
      Paired x w M ((b+K c)/p)
        (fun t => Samples.restart p (b + K (fun N => cost N t)) t)
        (fun t => Samples.restart p (K (fun N => done N t)) t)
        (fun t f => Samples.restart p (K (fun N => E N t f)) t)
        (U.pay paid) (U.go ready) (U.submit F)

theorem synchronize_dense (old : Emits x w M c cost done E) :
    ∃ paid ready F, Paired x w M c cost done E paid ready F := by
  classical
  induction old with
  | finish last complete => exact ⟨_,_,_,.finish last complete⟩
  | first early two fresh _ ih =>
    choose! paid ready F valid using ih
    exact ⟨_,_,_,.first early two fresh valid⟩
  | trial window stage _ ih =>
    choose! paid ready F valid using ih
    obtain ⟨Z,eq,inj,U,act⟩ := dense_realize stage
    exact ⟨_,_,_,.trial window stage eq inj act valid⟩

namespace Paired
variable (run : Paired x w M c cost done E paid ready F)
include run

theorem original : Emits x w M c cost done E := by
  induction run with
  | finish last complete => exact .finish last complete
  | first early two fresh _ ih => exact .first early two fresh ih
  | trial window stage _ _ _ _ ih => exact .trial window stage ih

theorem law (size : Fintype.card I = Fintype.card G) (t : ℕ) :
    Moment (fun z => Route x w M z.1 z.2) (ready t) (F t) ∧ ready t ≤ 1 := by
  induction run with
  | finish last solved => exact ⟨Moment.point (.finish last solved),le_rfl⟩
  | @first M i c cost done paid ready E F early two fresh _ ih =>
    apply Outputs.averaged (pair_count_pos two) (d:=fun j => ready j t) (E:=fun j => F j t)
    intro j hj
    exact ⟨(ih j hj).1.weaken (fun _ h => .first early fresh hj h),(ih j hj).2⟩
  | @trial M p b K c cost done paid ready E F range stage Z eq inj U record _ ih =>
    have h := dense_sound record eq inj range size
    exact h.children (child:=ready) (E:=F) t
      (fun N hn pos => ⟨(ih N hn).1.weaken (fun _ path => .trial range stage pos path),
        (ih N hn).2⟩)

theorem tends (size : Fintype.card I = Fintype.card G) :
    Tendsto paid atTop (nhds c) ∧ Tendsto ready atTop (nhds 1) := by
  induction run with
  | finish => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | @first M i c cost done paid ready E F early two fresh _ ih =>
    refine ⟨(tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).1.const_add _)).div_const _,?_⟩
    have lim := (tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).2)).div_const (M.holes.offDiag.card:ℝ)
    simpa only [sum_const,nsmul_eq_mul,mul_one,div_self (pair_count_pos two).ne'] using lim
  | @trial M p b K c cost done paid ready E F range stage Z eq inj U record _ ih =>
    have h := dense_sound record eq inj range size
    exact ⟨h.limit_pay (child:=paid) (v:=c) (fun N h => (ih N h).1),
      h.finishes (stage.contract size range).rule (child:=ready) (fun N h => (ih N h).2)⟩

theorem same_limit (size : Fintype.card I = Fintype.card G)
    {f : ℕ → ((I ≃ G) × (I ≃ G)) → ℝ} {g : ((I ≃ G) × (I ≃ G)) → ℝ}
    (lim : ∀ z, Tendsto (fun t => f t z) atTop (nhds (g z))) :
    ∃ B, Tendsto (fun t => E t g) atTop (nhds B) ∧
      Tendsto (fun t => F t (f t)) atTop (nhds B) := by
  classical
  induction run with
  | finish last solved => exact ⟨_,tendsto_const_nhds,lim _⟩
  | @first M i c cost done paid ready E F early two fresh _ ih =>
    choose! B rules using ih
    refine ⟨(∑ j ∈ M.holes.offDiag, B j)/M.holes.offDiag.card,?_,?_⟩
    · exact (tendsto_finsetSum M.holes.offDiag (fun j hj => (rules j hj).1)).div_const _
    exact (tendsto_finsetSum M.holes.offDiag (fun j hj => (rules j hj).2)).div_const _
  | @trial M p b K c cost done paid ready E F range stage Z eq inj U record _ ih =>
    choose! B rules using ih
    refine ⟨K B/p,?_,?_⟩
    · simpa only [zero_add] using (stage.contract size range).limit 0
        (cost:=fun N t => E N t g) (c:=B) (fun N h => (rules N h).1)
    exact (dense_sound record eq inj range size).limit_go
      (child:=fun N t => F N t (f t)) (v:=B) (fun N h => (rules N h).2)

end Paired
end ModularGame.Operational.Early

end

/-!
# Increasing output laws under the two simultaneous cutoffs
-/
open Finset
noncomputable section
namespace ModularGame.Operational.Early
open Samples Support

theorem restart_grows {p s : ℕ → ℝ} (hi : ∀ t, p t ≤ 1) (less : Antitone p)
    (nn : ∀ t, 0 ≤ s t) (more : Monotone s) :
    Monotone (fun t => restart (p t) (s t) t) := by
  intro i j ij
  have pos (t : ℕ) : 0 ≤ restart (p j) (s j) t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact add_nonneg (nn j) (mul_nonneg (sub_nonneg.mpr (hi j)) ih)
  have both (t : ℕ) : restart (p i) (s i) t ≤ restart (p j) (s j) t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      apply add_le_add (more ij)
      exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hi i))).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (less ij) 1) (pos t))
  exact (both i).trans
    (Reserve.cut_restart_mono (hi j) (u:=fun _ => s j) (fun _ => nn j) monotone_const ij)

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m w Q R : ℕ} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
  {U : Response I G}

theorem Actual.lower (act : Actual x Z M w Q R p b K U) (mp : 0 < M.holes.card) :
    Antitone U.exit := by
  obtain ⟨a,c,policy,sample,fee,run,tr,rfl,rfl,rfl,rfl⟩ := act
  let r := rate x w Q R policy
  let missing := fun N T => 1-r N T
  have monotone : Monotone (sample missing) := by
    refine tr.increases (fun N T held => sub_nonneg.mpr ?_)
    exact mass_upper held.ok (by rw [held.holes]; exact mp) R (policy T)
  have total (t : ℕ) : sample (fun _ _ => 1) t = sample missing t + sample r t := by
    have h := (tr.law t).1.plus (fun z => missing z.1 z.2) (fun z => r z.1 z.2)
    simpa only [missing, sub_add_cancel] using h
  intro i j ij
  change 1 - sample (fun _ _ => 1) j + sample r j ≤
    1 - sample (fun _ _ => 1) i + sample r i
  linarith only [monotone ij, total i, total j]

theorem Actual.growing (act : Actual x Z M w Q R p b K U)
    (mp : 0 < M.holes.card) {child : Matching I G → ℕ → ℝ}
    (nn : ∀ N, Reached x M.holes.card w Q R N → ∀ t, 0 ≤ child N t)
    (more : ∀ N, Reached x M.holes.card w Q R N → Monotone (child N)) :
    Monotone (U.go child) := by
  have lo := act.lower mp
  obtain ⟨a,c,policy,sample,fee,run,tr,rfl,rfl,rfl,rfl⟩ := act
  let v t N := child N t
  let z t := passed sample R policy t (v t)
  have law (t : ℕ) := (attempt_law tr mp R policy t).1
  apply restart_grows (p:=stop sample R policy) (s:=z)
    (fun t => (attempt_law tr mp R policy t).2.2) lo
  · intro t
    exact Reserve.cut_nonnegative (law t) (u:=v t) (fun N h => nn N h t)
  intro i j ij
  have h : Monotone (fun t => passed sample R policy t (v i)) := by
    apply tr.increases (u:=fun N T => phase N R (policy T) (v i))
    intro N T held
    have valid := phase_law held.ok R (policy T)
    rw [held.holes] at valid
    exact Reserve.cut_nonnegative valid (fun N h => nn N h i)
  exact (h ij).trans ((law j).mono (fun N h => more N h ij))

end ModularGame.Operational.Early

end

/-!
# Monotonicity of the entire adaptive processes
-/
open Finset
noncomputable section
namespace ModularGame.Operational.Early
open Matching Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {w B L r : ℕ} {c : ℝ} {cost done paid ready : ℕ → ℝ} {E F : TestsOf I G}
  {eval : (Matching I G → ℝ) → ℝ} {cut : (Matching I G → ℝ) → ℕ → ℝ}

theorem CappedDelivery.monotone (run : CappedDelivery x Z w B L r M c cost done eval cut)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ B)
    {f : Matching I G → ℝ} (nn : ∀ N, 0 ≤ f N) : Monotone (cut f) := by
  induction run with
  | finish last => exact monotone_const
  | @first M i _ _ done _ cut active early two fresh _ ih =>
    intro a b le
    exact div_le_div_of_nonneg_right (sum_le_sum (fun j hj => ih j hj le)) (Nat.cast_nonneg _)
  | @trial M p b K c cost done eval cut window stage U record children ih =>
    have step (N) (h : Reached x M.holes.card w
        (Partial.packets (Fintype.card G) M.holes.card Z.card B) r N) :
        Partial.Progress x M.holes.card w L r N := by
      have gain := window.gain h.gain
      have pos := Nat.pos_of_mul_pos_left ((Nat.sub_pos_of_lt window.active).trans_le gain)
      exact ⟨h.ok,h.floor,by omega,gain⟩
    exact record.growing window.range.mp (child:=fun N => cut N f)
      (fun N h t => Reserve.cut_nonnegative ((children N (step N h)).law size cap t).1
        (u:=f) (fun _ _ => nn _))
      (fun N h => ih N (step N h))

theorem Paired.monotone (run : Paired x w M c cost done E paid ready F)
    (size : Fintype.card I = Fintype.card G)
    {f : ((I ≃ G) × (I ≃ G)) → ℝ} (nn : ∀ z, 0 ≤ f z) :
    Monotone (fun t => F t f) := by
  induction run with
  | finish last solved => exact monotone_const
  | @first M i c cost done paid ready E F early two fresh _ ih =>
    intro a b le
    exact div_le_div_of_nonneg_right (sum_le_sum (fun j hj => ih j hj le)) (Nat.cast_nonneg _)
  | @trial M p b K c cost done paid ready E F range stage Z eq inj U record children ih =>
    exact record.growing range.range.mp (child:=fun N t => F N t f)
      (fun N h t => Reserve.cut_nonnegative ((children N (h.progress range)).law size t).1
        (u:=f) (fun _ _ => nn _))
      (fun N h => ih N (h.progress range))

end ModularGame.Operational.Early

end

/-!
# Simultaneously capped endpoints for the two early matching processes
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Matching Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {Z : Finset I} {w B L R : ℕ}

theorem partial_capped (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ B)
    (setting : Partial.Setting (Fintype.card G) Z.card w B L R) (small : R ≤ Fintype.card G) :
    let M := Matching.empty I G
    let P := fun N : Matching I G => N.Valid x ∧ N.pending.card = R
    ∃ c cost done eval cut, CappedDelivery x Z w B L R M c cost done eval cut ∧
      c * Z.card ≤ Partial.budget (Fintype.card G) w L ∧
      Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
      (∀ t, Moment P (done t) (fun u => cut u t) ∧ done t ≤ 1) ∧
      Moment P 1 eval ∧
      (∀ f, (∀ N, 0 ≤ f N) → Monotone (cut f)) ∧
      ∀ f, Tendsto (cut f) atTop (nhds (eval f)) := by
  intro M P
  obtain ⟨c,cost,done,run,_,_,bound,_⟩ := Partial.partial_abelian size cap setting small
  obtain ⟨eval,cut,law⟩ := Reserve.deliver run
  obtain ⟨paid,ready,packet,actual⟩ := synchronize law
  obtain ⟨cost_lim,done_lim⟩ := actual.tends size cap
  have good (N) (path : Partial.Route x Z w B L R M N) : P N :=
    path.result size cap (Matching.empty_valid x)
  refine ⟨_,_,_,_,_,actual,bound,cost_lim,done_lim,?_,(law.law size cap).weaken good,
    fun f nn => actual.monotone size cap nn,?_⟩
  · intro t
    obtain ⟨stage,le⟩ := actual.law size cap t
    exact ⟨stage.weaken good,le⟩
  intro f
  exact actual.varies size cap (u:=fun _ => f) (v:=f) (fun _ => tendsto_const_nhds)

theorem dense_capped (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) :
    let M := Matching.empty I G
    let P := fun z : (I ≃ G) × (I ≃ G) => ∀ i, x i = z.1 i + z.2 i
    ∃ c cost done E paid ready F μ,
      Paired x w M c cost done E paid ready F ∧ c * (support x:ℝ) ≤ (Support.budget (Fintype.card G) w:ℝ) ∧
      Tendsto paid atTop (nhds c) ∧ Tendsto ready atTop (nhds 1) ∧
      Outputs.Law P ready F ∧ Outputs.Grows F ∧ Moment P 1 μ ∧
      ∀ f, Tendsto (fun t => E t f) atTop (nhds (μ f)) ∧
        Tendsto (fun t => F t f) atTop (nhds (μ f)) := by
  intro M P
  obtain ⟨c,cost,done,run,_,_,bound,_⟩ := dense_abelian size zero big lo
  obtain ⟨E,kernel⟩ := run.emits
  obtain ⟨paid,ready,F,actual⟩ := synchronize_dense kernel
  obtain ⟨cost_lim,done_lim⟩ := actual.tends size
  have law : Outputs.Law P ready F := by
    intro t
    obtain ⟨ok,le⟩ := actual.law size t
    exact ⟨ok.weaken (fun _ path => path.result),le⟩
  have both (f) := actual.same_limit size (f:=fun _ => f) (g:=f)
    (fun _ => tendsto_const_nhds)
  have settled : Outputs.Settles F := by
    intro f
    obtain ⟨b,_,h⟩ := both f
    exact ⟨b,h⟩
  obtain ⟨μ,legal,lim⟩ := settled.limit law done_lim
  refine ⟨_,_,_,_,_,_,_,_,actual,bound,cost_lim,done_lim,law,fun f nn =>
    actual.monotone size nn,legal,?_⟩
  intro f
  obtain ⟨b,old,h⟩ := both f
  exact ⟨(tendsto_nhds_unique h (lim f)) ▸ old,lim f⟩

end ModularGame.Operational.Early

end
