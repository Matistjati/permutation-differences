import ModularGame.Reserve.Early

/-!
# The distribution at the end of early placement

The continuation operator is defined jointly with the cost and the
probability of completion, following exactly the same recursion.
The limit theorem holds for every real-valued test of the output
matching. This allows the probability of later success to depend on
the entire earlier history represented by that matching.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Matching Support

variable {A B : Type*} {P : A → Prop} {R : B → Prop}
  {K : (A → ℝ) → ℝ} {p : ℝ} {f : A → (B → ℝ) → ℝ}

theorem restrict_positive [Finite A] (h : Moment P p K) :
    Moment (fun a => P a ∧ 0 < mass K a) p K := by
  classical
  let _ := Fintype.ofFinite A
  refine ⟨h.constant,?_,h.plus,h.scale,?_⟩
  · intro u v le
    rw [h.expand,h.expand v]
    refine sum_le_sum ?_
    intro a _
    rcases (h.nonneg a).eq_or_lt with zero|pos
    · simp [← zero]
    exact mul_le_mul_of_nonneg_right (le a ⟨h.supported pos,pos⟩) pos.le
  · intro u v lim
    simp only [h.expand]
    apply tendsto_finsetSum
    intro a _
    rcases (h.nonneg a).eq_or_lt with zero|pos
    · simp only [← zero,mul_zero]
      exact tendsto_const_nhds
    exact (lim a ⟨h.supported pos,pos⟩).mul_const _

theorem equal_on (h : Moment P p K) {u v : A → ℝ} (eq : ∀ a, P a → u a = v a) :
    K u = K v :=
  le_antisymm (h.mono fun a ha => (eq a ha).le) (h.mono fun a ha => (eq a ha).ge)

theorem compose (h : Moment P p K) (kernels : ∀ a, P a → Moment R 1 (f a)) :
    Moment R p (fun u => K (fun a => f a u)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c
    exact (equal_on h (v:=fun _ => c) (fun a ha =>
      ((kernels a ha).constant c).trans (one_mul _))).trans (h.constant c)
  · intro u v le
    exact h.mono (fun a ha => (kernels a ha).mono le)
  · intro u v
    exact (equal_on h (fun a ha => (kernels a ha).plus u v)).trans
      (h.plus (fun a => f a u) (fun a => f a v))
  · intro c u
    exact (equal_on h (fun a ha => (kernels a ha).scale c u)).trans
      (h.scale c (fun a => f a u))
  · intro u v lim
    exact h.tends (u:=fun t a => f a (u t)) (v:=fun a => f a v)
      (fun a ha => (kernels a ha).tends lim)

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {w F L r : ℕ} {c : ℝ} {cost done : ℕ → ℝ}
  {eval : (Matching I G → ℝ) → ℝ} {cut : (Matching I G → ℝ) → ℕ → ℝ}

inductive Delivery (x : I → G) (Z : Finset I) (w F L R : ℕ) :
    Matching I G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) →
    ((Matching I G → ℝ) → ℝ) → ((Matching I G → ℝ) → ℕ → ℝ) → Prop
  | finish {M : Matching I G} (last : M.holes.card = R) :
      Delivery x Z w F L R M 0 (fun _ => 0) (fun _ => 1) (fun u => u M) (fun u _ => u M)
  | first {M : Matching I G} {i : I} {c : G×G → ℝ} {cost done : G×G → ℕ → ℝ}
      {eval : G×G → (Matching I G → ℝ) → ℝ} {cut : G×G → (Matching I G → ℝ) → ℕ → ℝ}
      (active : R < M.holes.card) (early : Partial.Individual (Fintype.card G) M.holes.card Z.card w)
      (two : 1 < M.holes.card) (fresh : i ∉ M.used)
      (children : ∀ j ∈ M.holes.offDiag,
        Delivery x Z w F L R (M.draw x i j) (c j) (cost j) (done j) (eval j) (cut j)) :
      Delivery x Z w F L R M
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
      (children : ∀ N, Partial.Progress x M.holes.card w L R N → Delivery x Z w F L R N (c N) (cost N) (done N) (eval N) (cut N)) :
      Delivery x Z w F L R M ((b+K c)/p)
        (fun t => Samples.restart p (b + K (fun N => cost N t)) t)
        (fun t => Samples.restart p (K (fun N => done N t)) t)
        (fun u => K (fun N => eval N u)/p)
        (fun u t => Samples.restart p (K (fun N => cut N u t)) t)

omit [Fintype I] in
theorem deliver (run : Partial.Process x Z w F L r M c cost done) :
    ∃ eval cut, Delivery x Z w F L r M c cost done eval cut := by
  classical
  induction run with
  | finish last => exact ⟨_,_,.finish last⟩
  | first active early two fresh _ ih =>
    choose! eval cut ok using ih
    exact ⟨_,_,.first active early two fresh ok⟩
  | trial window stage _ ih =>
    choose! eval cut ok using ih
    exact ⟨_,_,.trial window stage ok⟩

namespace Delivery
variable (run : Delivery x Z w F L r M c cost done eval cut)
include run

omit [Fintype I] in
theorem process : Partial.Process x Z w F L r M c cost done := by
  induction run with
  | finish last => exact .finish last
  | first active early two fresh _ ih => exact .first active early two fresh ih
  | trial window stage _ ih => exact .trial window stage ih

theorem tends (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F)
    (u : Matching I G → ℝ) : Tendsto (cut u) atTop (nhds (eval u)) := by
  induction run with
  | finish => exact tendsto_const_nhds
  | @first M _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact (tendsto_finsetSum M.holes.offDiag ih).div_const _
  | @trial M p b K c cost done eval cut range stage _ ih =>
    have rule := stage.contract size cap range
    simpa only [zero_add] using rule.limit 0 (cost:=fun N => cut N u) (c:=fun N => eval N u) ih

theorem law (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) :
    Moment (Partial.Route x Z w F L r M) 1 eval := by
  let _ := finite_matching I G
  induction run with
  | finish last => exact Moment.point (.finish last)
  | @first M i _ _ _ eval _ active early two fresh _ ih =>
    have step : Moment (Partial.Route x Z w F L r M)
        (∑ _j ∈ M.holes.offDiag, (1:ℝ))
        (fun u => ∑ j ∈ M.holes.offDiag, eval j u) :=
      Moment.sum _ (p:=fun _ => 1) (eval:=eval) (fun j hj =>
        (ih j hj).weaken (fun _ path => .first active early fresh hj path))
    have den := pair_count_pos two
    simpa only [sum_const,nsmul_eq_mul,mul_one,div_self den.ne'] using step.div den.le
  | @trial M p b K c cost done eval cut window stage _ ih =>
    have rule := stage.contract size cap window
    have step : Moment (Partial.Route x Z w F L r M) p (fun u => K (fun N => eval N u)) :=
      compose (restrict_positive rule.rule) (f:=eval) (fun N pos =>
        (ih N pos.1).weaken (fun _ path => .trial window stage pos.2 path))
    simpa only [div_self rule.positive.ne'] using step.div rule.positive.le

theorem varies (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F)
    {u : ℕ → Matching I G → ℝ} {v : Matching I G → ℝ}
    (lim : ∀ Q, Tendsto (fun t => u t Q) atTop (nhds (v Q))) :
    Tendsto (fun t => cut (u t) t) atTop (nhds (eval v)) := by
  induction run with
  | finish last => exact lim _
  | @first M _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact (tendsto_finsetSum M.holes.offDiag ih).div_const _
  | @trial M p b K c cost done eval cut range stage _ ih =>
    have rule := stage.contract size cap range
    simpa only [zero_add] using rule.limit 0 (cost:=fun N t => cut N (u t) t)
      (c:=fun N => eval N v) ih

end Delivery

def Started (x : I → G) (F L r w : ℕ) (c : ℝ) (cost done : ℕ → ℝ)
    (eval : (Matching I G → ℝ) → ℝ) (cut : (Matching I G → ℝ) → ℕ → ℝ) :=
  let Z := light univ x F
  Delivery x Z w (min F Z.card) (8*L) r (Matching.empty I G) c cost done eval cut ∧
  c ≤ earlyPrice (Fintype.card G) L w ∧
  Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
  Moment (EarlyRoute x F L r w) 1 eval ∧ ∀ u, Tendsto (cut u) atTop (nhds (eval u))

theorem Early.start (s : Early x F L r w) (size : Fintype.card I = Fintype.card G) :
    ∃ c cost done eval cut, Started x F L r w c cost done eval cut := by
  obtain ⟨c,cost,done,run,price,ends,cap,_⟩ := s
  obtain ⟨eval,cut,plan⟩ := deliver run
  exact ⟨c,cost,done,eval,cut,plan,cap,price,ends,plan.law size (light_cap _ _),
    plan.tends size (light_cap _ _)⟩

end ModularGame.Reserve
