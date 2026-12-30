import ModularGame.Partial.Price

/-!
# Adaptive construction with repeated dense stages

A shared cutoff t allows at most t joint attempts per dense state.
Within a joint attempt, exchanges use the exact accepted law whose
geometric implementation is analyzed separately.
-/
open Finset Filter
open scoped Classical
noncomputable section
namespace ModularGame.Partial
open Matching Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I} {w F L R : ℕ}
  {c : ℝ} {cost done : ℕ → ℝ}

inductive Process (x : I → G) (Z : Finset I) (w F L R : ℕ) :
    Matching I G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | finish {M : Matching I G} (last : M.holes.card = R) :
      Process x Z w F L R M 0 (fun _ => 0) (fun _ => 1)
  | first {M : Matching I G} {i : I} {c : G×G → ℝ} {cost done : G×G → ℕ → ℝ}
      (active : R < M.holes.card) (early : Individual (Fintype.card G) M.holes.card Z.card w)
      (two : 1 < M.holes.card) (fresh : i ∉ M.used)
      (children : ∀ j ∈ M.holes.offDiag,
        Process x Z w F L R (M.draw x i j) (c j) (cost j) (done j)) :
      Process x Z w F L R M
        ((∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + c j))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + cost j t))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, done j t)/M.holes.offDiag.card)
  | trial {M : Matching I G} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
      {c : Matching I G → ℝ} {cost done : Matching I G → ℕ → ℝ}
      (range : Window (Fintype.card G) M.holes.card Z.card w F L R)
      (stage : Stage x Z M w F R p b K)
      (children : ∀ N, Progress x M.holes.card w L R N → Process x Z w F L R N (c N) (cost N) (done N)) :
      Process x Z w F L R M ((b+K c)/p)
        (fun t => Samples.restart p (b + K (fun N => cost N t)) t)
        (fun t => Samples.restart p (K (fun N => done N t)) t)

theorem process_exists {M : Matching I G} (size : Fintype.card I = Fintype.card G)
    (setting : Setting (Fintype.card G) Z.card w F L R)
    (ok : M.Valid x) (floor : R ≤ M.holes.card) :
    ∃ c cost done, Process x Z w F L R M c cost done := by
  rcases floor.eq_or_lt with last|active
  · exact ⟨_,_,_,.finish last.symm⟩
  have mp := setting.rp.trans active
  by_cases early : Individual (Fintype.card G) M.holes.card Z.card w
  · have two : 1 < M.holes.card := by have := setting.rp; omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < M.pending.card by rwa [ok.pending_holes size])
    have fresh := mem_pending.mp hi
    have child (j : G×G) : ∃ c cost done, j ∈ M.holes.offDiag →
        Process x Z w F L R (M.draw x i j) c cost done := by
      by_cases good : j ∈ M.holes.offDiag
      · have step := draw_holes ok fresh good
        obtain ⟨c,cost,done,sub⟩ := process_exists size setting
          ((draw_exec ok fresh good).valid ok) (by rw [step]; omega)
        exact ⟨c,cost,done,fun _ => sub⟩
      exact ⟨0,fun _ => 0,fun _ => 0,fun h => False.elim (good h)⟩
    choose c cost done children using child
    exact ⟨_,_,_,.first active early two fresh children⟩
  unfold Individual Early at early
  push Not at early
  have range : Window (Fintype.card G) M.holes.card Z.card w F L R :=
    ⟨setting,active,early.2,early.1.1,early.1.2⟩
  obtain ⟨p,b,K,stage⟩ := stage_exists ok size range
  have child (N : Matching I G) : ∃ c cost done, Progress x M.holes.card w L R N →
      Process x Z w F L R N c cost done := by
    by_cases good : Progress x M.holes.card w L R N
    · obtain ⟨c,cost,done,sub⟩ := process_exists size setting good.ok good.floor
      exact ⟨c,cost,done,fun _ => sub⟩
    exact ⟨0,fun _ => 0,fun _ => 0,fun h => False.elim (good h)⟩
  choose c cost done children using child
  exact ⟨_,_,_,.trial range stage children⟩
termination_by M.holes.card
decreasing_by
  · rw [step]; omega
  exact good.less

theorem Process.tends (run : Process x Z w F L R M c cost done)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) :
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) := by
  induction run with
  | finish => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | @first M i c cost done _ _ two _ _ ih =>
    refine ⟨(tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).1.const_add _)).div_const _,?_⟩
    have lim := (tendsto_finsetSum M.holes.offDiag
      (fun j hj => (ih j hj).2)).div_const (M.holes.offDiag.card:ℝ)
    simpa only [sum_const,nsmul_eq_mul,mul_one,div_self (pair_count_pos two).ne'] using lim
  | @trial M p b K c cost done range stage _ ih =>
    have rule := stage.contract size cap range
    exact ⟨rule.limit b (cost:=cost) (c:=c) (fun N h => (ih N h).1),
      rule.finishes (done:=done) (fun N h => (ih N h).2)⟩

theorem Process.bound (run : Process x Z w F L R M c cost done)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F)
    (setting : Setting (Fintype.card G) Z.card w F L R) (ok : M.Valid x) :
    c ≤ value (Fintype.card G) M.holes.card w L R / Z.card := by
  induction run with
  | finish last => simp [value,last,Few.credit]
  | @first M i c cost done active early two fresh _ ih =>
    apply prefix_cost ok setting active early two i
    intro j hj
    have step := draw_holes ok fresh hj
    have le := ih j hj ((draw_exec ok fresh hj).valid ok)
    rwa [step] at le
  | trial range stage _ ih =>
    exact (stage.contract size cap range).pay setting.sp range.active (fun N h => ih N h h.ok)

end ModularGame.Partial
