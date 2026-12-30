import ModularGame.Support.Price

/-!
# Adaptive construction with repeated dense stages

A shared cutoff t allows at most t joint attempts per dense state.
Within a joint attempt, exchanges use the exact accepted law whose
geometric implementation is analyzed separately.
-/
open Finset Filter
open scoped Classical
noncomputable section
namespace ModularGame.Support
open Matching

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {w : ℕ}
  {c : ℝ} {cost done : ℕ → ℝ}

def Finished (M : Matching I G) (x : I → G) (a b : I ≃ G) (z : ℕ) :=
  (∀ i, x i = a i + b i) ∧ z ≤ M.holes.card * Fintype.card G ∧
  ∃ P, Exec x M P z ∧ P.pending.card = 1 ∧ ∀ i ∈ P.used, a i = P.dest x i ∧ b i = -P.src i

theorem finish (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (ok : M.Valid x) (mp : 0 < M.holes.card) :
    ∃ a b z, Finished M x a b z := by
  have eq := ok.pending_holes size
  obtain ⟨P,z,seq,last,cost⟩ := tail_run ok size (by rwa [eq])
  obtain ⟨i,hi⟩ := card_eq_one.mp last
  obtain ⟨p,q,diff,keep⟩ := (seq.valid ok).finish size hi zero
  refine ⟨q,p.trans (Equiv.neg G),z,?_,by rwa [← eq],P,seq,last,?_⟩
  · intro j
    change x j = q j + -p j
    rw [← sub_eq_add_neg,diff]
  intro j hj
  exact ⟨(keep _ hj).2,congrArg Neg.neg (keep _ hj).1⟩

inductive Process (x : I → G) (w : ℕ) :
    Matching I G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | finish {M : Matching I G} {a b : I ≃ G} {z : ℕ}
      (last : Last (Fintype.card G) M.holes.card (support x) w)
      (complete : Finished M x a b z) :
      Process x w M z (fun _ => z) (fun _ => 1)
  | first {M : Matching I G} {i : I} {c : G×G → ℝ} {cost done : G×G → ℕ → ℝ}
      (early : Early (Fintype.card G) M.holes.card (support x) w)
      (two : 1 < M.holes.card) (fresh : i ∉ M.used)
      (children : ∀ j ∈ M.holes.offDiag,
        Process x w (M.draw x i j) (c j) (cost j) (done j)) :
      Process x w M
        ((∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + c j))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + cost j t))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, done j t)/M.holes.offDiag.card)
  | trial {M : Matching I G} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
      {c : Matching I G → ℝ} {cost done : Matching I G → ℕ → ℝ}
      (range : Dense (Fintype.card G) M.holes.card (support x) w)
      (stage : Stage x M w p b K)
      (children : ∀ N, Progress x M.holes.card w N → Process x w N (c N) (cost N) (done N)) :
      Process x w M ((b+K c)/p)
        (fun t => Samples.restart p (b + K (fun N => cost N t)) t)
        (fun t => Samples.restart p (K (fun N => done N t)) t)

theorem process_exists {M : Matching I G} (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (big : Fintype.card G < 2^w) (lo : 16 ≤ w)
    (ok : M.Valid x) (mp : 0 < M.holes.card) :
    ∃ c cost done, Process x w M c cost done := by
  by_cases last : Last (Fintype.card G) M.holes.card (support x) w
  · obtain ⟨a,b,z,solved⟩ := finish size zero ok mp
    exact ⟨_,_,_,.finish last solved⟩
  unfold Last at last
  push Not at last
  by_cases early : Early (Fintype.card G) M.holes.card (support x) w
  · have two := (fixed_big (by omega : 0 < w)).trans_lt last.1
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < M.pending.card by rwa [ok.pending_holes size])
    have fresh := mem_pending.mp hi
    have child (j : G×G) : ∃ c cost done, j ∈ M.holes.offDiag →
        Process x w (M.draw x i j) c cost done := by
      by_cases good : j ∈ M.holes.offDiag
      · have step := draw_holes ok fresh good
        obtain ⟨c,cost,done,sub⟩ := process_exists size zero big lo
          ((draw_exec ok fresh good).valid ok) (by rw [step]; omega)
        exact ⟨c,cost,done,fun _ => sub⟩
      exact ⟨0,fun _ => 0,fun _ => 0,fun h => False.elim (good h)⟩
    choose c cost done children using child
    exact ⟨_,_,_,.first early two fresh children⟩
  unfold Early at early
  push Not at early
  have range : Dense (Fintype.card G) M.holes.card (support x) w :=
    ⟨big,lo,support_bound x,early.1,last.2.le,last.1.le,early.2⟩
  obtain ⟨p,b,K,stage⟩ := stage_exists ok size range
  have child (N : Matching I G) : ∃ c cost done, Progress x M.holes.card w N →
      Process x w N c cost done := by
    by_cases good : Progress x M.holes.card w N
    · obtain ⟨c,cost,done,sub⟩ := process_exists size zero big lo good.ok good.pos
      exact ⟨c,cost,done,fun _ => sub⟩
    exact ⟨0,fun _ => 0,fun _ => 0,fun h => False.elim (good h)⟩
  choose c cost done children using child
  exact ⟨_,_,_,.trial range stage children⟩
termination_by M.holes.card
decreasing_by
  · rw [step]; omega
  exact good.less

theorem Process.tends (run : Process x w M c cost done)
    (size : Fintype.card I = Fintype.card G) :
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) := by
  induction run with
  | finish => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | @first M i c cost done _ two _ _ ih =>
    refine ⟨(tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).1.const_add _)).div_const _,?_⟩
    have lim := (tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).2)).div_const (M.holes.offDiag.card:ℝ)
    simpa only [sum_const,nsmul_eq_mul,mul_one,div_self (pair_count_pos two).ne'] using lim
  | @trial M p b K c cost done range stage _ ih =>
    have rule := stage.contract size range
    exact ⟨rule.limit b (cost:=cost) (c:=c) (fun N h => (ih N h).1),
      rule.finishes (done:=done) (fun N h => (ih N h).2)⟩

theorem Process.bound (run : Process x w M c cost done)
    (size : Fintype.card I = Fintype.card G) (wp : 0 < w)
    (ok : M.Valid x) (mp : 0 < M.holes.card) :
    c ≤ value (Fintype.card G) M.holes.card w / support x := by
  induction run with
  | finish last complete =>
    apply le_trans (Nat.cast_le.mpr complete.2.1)
    exact (le_div_iff₀ (support_pos size x)).mpr (last.cost wp (support_bound x))
  | @first M i c cost done early two fresh _ ih =>
    apply prefix_cost ok size wp early two i
    intro j hj
    have step := draw_holes ok fresh hj
    have le := ih j hj ((draw_exec ok fresh hj).valid ok) (by rw [step]; omega)
    rwa [step] at le
  | trial range stage _ ih =>
    exact (stage.contract size range).pay size mp (fun N h => ih N h h.ok h.pos)

end ModularGame.Support
