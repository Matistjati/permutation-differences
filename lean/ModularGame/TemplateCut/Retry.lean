import ModularGame.TemplateCut.Kernel
import ModularGame.Operational.Partial.Synchronized

/-!
# Restart at a common cutoff

A block can return a finished state, return an unfinished state or stop
at an inner timeout. Only the second case starts another block. The
setup allowance is spent once per attempted block, even on timeout.
Only a finished state incurs the final completion allowance.
-/
open Finset Filter
open scoped Classical
noncomputable section
namespace ModularGame.TemplateCut
open Template Reserve Operational.Early

variable {A B : Type*} {l : Law A} {J : Cap A}

namespace Cap

def success (J : Cap A) (p : A → Prop) (t : ℕ) :=
  J.out t (fun a => if p a then 1 else 0)

def exit (J : Cap A) (p : A → Prop) (t : ℕ) :=
  1 - J.out t (fun a => if p a then 0 else 1)

def bill (J : Cap A) (p : A → Prop) (base last : ℕ) (t : ℕ) :=
  J.cost t + base + J.success p t * last

def offer (J : Cap A) (p : A → Prop) (send : A → B) (t : ℕ) (f : B → ℝ) :=
  J.out t (fun a => if p a then f (send a) else 0)

def retry (J : Cap A) (p : A → Prop) (send : A → B) (base last : ℕ) : Cap B :=
  ⟨fun t => Samples.restart (J.exit p t) (J.bill p base last t) t,
   fun t => Samples.restart (J.exit p t) (J.success p t) t,
   fun t f => Samples.restart (J.exit p t) (J.offer p send t f) t⟩

end Cap

namespace Valid
variable (q : Valid l J) (p : A → Prop)
include q

theorem success_nonneg (t : ℕ) : 0 ≤ J.success p t :=
  cut_nonnegative (q.law t).1 (fun _ _ => by split <;> norm_num)

theorem success_mono : Monotone (J.success p) :=
  q.grows (fun a => if p a then 1 else 0) (by intro a; split <;> norm_num)

theorem success_limit : Tendsto (J.success p) atTop (nhds (l.prob p)) :=
  q.varies (f:=fun _ a => if p a then 1 else 0) (g:=fun a => if p a then 1 else 0)
    (fun _ _ => tendsto_const_nhds)

theorem success_le (t : ℕ) : J.success p t ≤ l.prob p :=
  q.dominated (f:=fun a => if p a then 1 else 0) (by intro a _; split <;> norm_num) t

theorem exit_eq (t : ℕ) : J.exit p t = 1 - J.done t + J.success p t := by
  have add := (q.law t).1.plus (fun a => if p a then 1 else 0)
    (fun a => if p a then 0 else 1)
  have both (a : A) :
      (if p a then (1:ℝ) else 0) + (if p a then 0 else 1) = 1 := by
    split <;> norm_num
  simp only [both,(q.law t).1.constant,mul_one] at add
  unfold Cap.exit Cap.success
  linarith only [add]

theorem success_exit (t : ℕ) : J.success p t ≤ J.exit p t := by
  rw [q.exit_eq p]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (q.law t).2)

theorem exit_upper (t : ℕ) : J.exit p t ≤ 1 :=
  sub_le_self _ (cut_nonnegative (q.law t).1 (fun _ _ => by split <;> norm_num))

theorem exit_decreases : Antitone (J.exit p) :=
  fun _ _ h => sub_le_sub_left (q.grows (fun a => if p a then 0 else 1)
    (by intro a; split <;> norm_num) h) 1

theorem exit_limit : Tendsto (J.exit p) atTop (nhds (l.prob p)) := by
  rw [tendsto_congr (q.exit_eq p)]
  simpa only [sub_self,zero_add] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub q.ends).add (q.success_limit p)

theorem exit_lower (t : ℕ) : l.prob p ≤ J.exit p t :=
  le_of_tendsto (q.exit_limit p) ((eventually_ge_atTop t).mono
    (fun _ h => q.exit_decreases p h))

variable (send : A → B) (base last : ℕ)

theorem bill_pos (t : ℕ) : 0 ≤ J.bill p base last t :=
  add_nonneg (add_nonneg (q.cost_nonneg t) (Nat.cast_nonneg _))
    (mul_nonneg (q.success_nonneg p t) (Nat.cast_nonneg _))

theorem bill_mono : Monotone (J.bill p base last) :=
  fun _ _ h => add_le_add (add_le_add (q.cost_mono h) le_rfl)
    (mul_le_mul_of_nonneg_right (q.success_mono p h) (Nat.cast_nonneg _))

theorem bill_limit : Tendsto (J.bill p base last) atTop
    (nhds (l.cost + base + l.prob p * last)) :=
  (q.price.add_const _).add ((q.success_limit p).mul_const _)

theorem retry_law {valid : B → Prop}
    (ok : ∀ a, l.reaches a → p a → valid (send a)) :
    Outputs.Law valid (J.retry p send base last).done (J.retry p send base last).out := by
  intro t
  have accepted : Support.Moment valid (J.success p t) (J.offer p send t) :=
    cut_compose (q.law t).1 (d:=fun a => if p a then 1 else 0)
      (f:=fun a f => if p a then f (send a) else 0)
      (fun a ha => Support.Moment.event (p a) (ok a ha))
  exact cut_restart (q.exit_upper p t) accepted (q.success_exit p t) t

theorem retry_grows : Outputs.Grows (J.retry p send base last).out := by
  intro f nn
  let u := fun a => if p a then f (send a) else 0
  have pos (a : A) : 0 ≤ u a := by
    unfold u
    split
    · exact nn _
    exact le_rfl
  exact restart_grows (q.exit_upper p) (q.exit_decreases p)
    (s:=fun t => J.out t u)
    (fun t => cut_nonnegative (q.law t).1 (fun a _ => pos a))
    (q.grows u pos)

theorem retry_cost_nonneg (t : ℕ) : 0 ≤ (J.retry p send base last).cost t :=
  Samples.restart_nonneg (q.exit_upper p t) (q.bill_pos p base last t) t

theorem retry_cost_mono : Monotone (J.retry p send base last).cost :=
  restart_grows (q.exit_upper p) (q.exit_decreases p)
    (q.bill_pos p base last) (q.bill_mono p base last)

variable (chance : 1/2 ≤ l.prob p)
include chance

theorem retry_price : Tendsto (J.retry p send base last).cost atTop
    (nhds ((l.cost + base + l.prob p * last) / l.prob p)) :=
  limit_retry (by linarith only [chance]) (q.exit_upper p)
    (q.exit_limit p) (q.bill_limit p base last)

theorem retry_ends : Tendsto (J.retry p send base last).done atTop (nhds 1) := by
  have pos : 0 < l.prob p := by linarith only [chance]
  have low : 1/8 ≤ l.prob p := by linarith only [chance]
  simpa only [Cap.retry,div_self pos.ne'] using
    limit_retry low (q.exit_upper p) (q.exit_limit p) (q.success_limit p)

theorem retry_varies {f : ℕ → B → ℝ} {g : B → ℝ}
    (lim : ∀ a, l.reaches a → p a → Tendsto (fun t => f t (send a)) atTop
      (nhds (g (send a)))) :
    Tendsto (fun t => (J.retry p send base last).out t (f t)) atTop
      (nhds (CorrectionKernel.payoff l p send g / l.prob p)) := by
  let u := fun t a => if p a then f t (send a) else 0
  have converge : Tendsto (fun t => J.out t (u t)) atTop
      (nhds (CorrectionKernel.payoff l p send g)) := by
    refine q.varies (f:=u) (g:=fun a => if p a then g (send a) else 0) ?_
    intro a ha
    by_cases h : p a
    · simpa only [u,ite_eq_left h] using lim a ha h
    simp only [u,ite_eq_right h]
    exact tendsto_const_nhds
  exact limit_retry (by linarith only [chance]) (q.exit_upper p) (q.exit_limit p) converge

omit chance q in
private theorem restart_le (l : Law A) (p : A → Prop) {a b d : ℝ} (lo : l.prob p ≤ a)
    (hi : a ≤ 1) (pos : 0 ≤ b) (bound : b ≤ d) (t : ℕ) :
    Samples.restart a b t ≤ l.restart p d t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Samples.restart,Law.restart]
    exact add_le_add bound (mul_le_mul (sub_le_sub_left lo 1) ih
      (Samples.restart_nonneg hi pos t) (sub_nonneg.mpr (l.prob_le p)))

omit chance in
theorem retry_cost_le (t : ℕ) :
    (J.retry p send base last).cost t ≤
      l.restart p (l.cost + base + l.prob p * last) t :=
  restart_le l p (q.exit_lower p t) (q.exit_upper p t) (q.bill_pos p base last t)
    (add_le_add (add_le_add (q.cost_le t) le_rfl)
      (mul_le_mul_of_nonneg_right (q.success_le p t) (Nat.cast_nonneg _))) t

omit chance in
theorem retry_done_le (t : ℕ) :
    (J.retry p send base last).done t ≤ l.restart p (l.prob p) t :=
  restart_le l p (q.exit_lower p t) (q.exit_upper p t)
    (q.success_nonneg p t) (q.success_le p t) t

omit chance in
theorem retry_dominated {f : B → ℝ} (nn : ∀ a, 0 ≤ f a) (t : ℕ) :
    (J.retry p send base last).out t f ≤ CorrectionKernel.eval l p send t f := by
  let u := fun a => if p a then f (send a) else 0
  have pos (a : A) (_ : l.reaches a) : 0 ≤ u a := by
    unfold u
    split
    · exact nn _
    exact le_rfl
  exact restart_le l p (q.exit_lower p t) (q.exit_upper p t)
    (cut_nonnegative (q.law t).1 pos) (q.dominated pos t) t

end Valid
end ModularGame.TemplateCut
