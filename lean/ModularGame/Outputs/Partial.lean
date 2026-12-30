import ModularGame.Reserve.Arrival

/-!
# Subprobability laws for truncated partial placement

The child kernels can lose different amounts of mass. Only branches
with strictly positive outer mass have to realize a legal route.
For nonnegative payoff functions, increasing the common retry cutoff
can only increase the recorded expectation.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Matching Support

variable {A B : Type*} {P : A → Prop} {R : B → Prop}
  {K : (A → ℝ) → ℝ} {p q : ℝ} {f : A → (B → ℝ) → ℝ} {d : A → ℝ}

theorem cut_compose (h : Moment P p K) (kernels : ∀ a, P a → Moment R (d a) (f a)) :
    Moment R (K d) (fun u => K (fun a => f a u)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c
    refine (equal_on h (v:=fun a => c*d a) (fun a ha => ?_)).trans ?_
    · exact ((kernels a ha).constant c).trans (mul_comm _ _)
    exact (h.scale c d).trans (mul_comm _ _)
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

theorem cut_restart (hi : p ≤ 1) (h : Moment P q K) (qt : q ≤ p) (t : ℕ) :
    Moment P (Samples.restart p q t) (fun u => Samples.restart p (K u) t) ∧
      Samples.restart p q t ≤ 1 := by
  induction t with
  | zero => exact ⟨Moment.zero P,zero_le_one⟩
  | succ t ih =>
    have nonneg := sub_nonneg.mpr hi
    have le := mul_le_mul_of_nonneg_left ih.2 nonneg
    simp only [Samples.restart]
    refine ⟨⟨?_,?_,?_,?_,?_⟩,by linarith⟩
    · intro c
      rw [ih.1.constant,h.constant]
      ring
    · intro u v e
      exact add_le_add (h.mono e) (mul_le_mul_of_nonneg_left (ih.1.mono e) nonneg)
    · intro u v
      rw [ih.1.plus,h.plus]
      ring
    · intro c u
      rw [ih.1.scale,h.scale]
      ring
    intro u v lim
    exact (h.tends lim).add ((ih.1.tends lim).const_mul _)

theorem cut_nonnegative (h : Moment P p K) {u : A → ℝ} (nn : ∀ a, P a → 0 ≤ u a) :
    0 ≤ K u := by
  exact le_trans (by rw [h.constant,mul_zero] : 0 ≤ K (fun _ => 0)) (h.mono nn)

theorem cut_upper (h : Moment P p K) {u : A → ℝ} (le : ∀ a, P a → u a ≤ 1) :
    K u ≤ p := by
  exact (h.mono le).trans_eq ((h.constant 1).trans (mul_one _))

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {w F L r : ℕ} {c : ℝ} {cost done : ℕ → ℝ}
  {eval : (Matching I G → ℝ) → ℝ} {cut : (Matching I G → ℝ) → ℕ → ℝ}

theorem Delivery.cut_law (delivery : Delivery x Z w F L r M c cost done eval cut)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) (t : ℕ) :
    Moment (Partial.Route x Z w F L r M) (done t) (fun u => cut u t) ∧ done t ≤ 1 := by
  let _ := finite_matching I G
  induction delivery with
  | finish last => exact ⟨Moment.point (.finish last),le_rfl⟩
  | @first M i _ _ done _ cut active early two fresh _ ih =>
    have step := Moment.sum (valid:=Partial.Route x Z w F L r M) M.holes.offDiag
      (p:=fun j => done j t) (eval:=fun j u => cut j u t)
      (fun j hj => (ih j hj).1.weaken (fun _ path => .first active early fresh hj path))
    have den := pair_count_pos two
    refine ⟨step.div den.le,(div_le_one den).mpr ?_⟩
    exact (sum_le_sum (fun j hj => (ih j hj).2)).trans_eq (by simp)
  | @trial M p b K c cost done eval cut window stage _ ih =>
    have rule := stage.contract size cap window
    have step := cut_compose (R:=Partial.Route x Z w F L r M)
      (restrict_positive rule.rule) (d:=fun N => done N t) (f:=fun N u => cut N u t)
      (fun N pos => (ih N pos.1).1.weaken (fun _ path => .trial window stage pos.2 path))
    exact cut_restart rule.upper step (cut_upper rule.rule (fun N h => (ih N h).2)) _

theorem cut_restart_mono (hi : p ≤ 1) {u : ℕ → ℝ} (nn : ∀ t, 0 ≤ u t)
    (mono : Monotone u) : Monotone (fun t => Samples.restart p (u t) t) := by
  intro i j ij
  have pos := sub_nonneg.mpr hi
  have left (a b : ℝ) (ab : a ≤ b) (t : ℕ) :
      Samples.restart p a t ≤ Samples.restart p b t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact add_le_add ab (mul_le_mul_of_nonneg_left ih pos)
  have right (r : ℝ) (rp : 0 ≤ r) : Monotone (Samples.restart p r) := by
    apply monotone_nat_of_le_succ
    intro t
    induction t with
    | zero => simpa [Samples.restart] using rp
    | succ t ih => exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih pos)
  exact (left _ _ (mono ij) i).trans (right _ (nn j) ij)

theorem Delivery.cut_mono (delivery : Delivery x Z w F L r M c cost done eval cut)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F)
    {u : Matching I G → ℝ} (nn : ∀ a, 0 ≤ u a) : Monotone (cut u) := by
  induction delivery with
  | finish last => exact monotone_const
  | @first M i _ _ done _ cut active early two fresh _ ih =>
    intro a b le
    exact div_le_div_of_nonneg_right (sum_le_sum (fun j hj => ih j hj le)) (Nat.cast_nonneg _)
  | @trial M p b K c cost done eval cut window stage children ih =>
    have rule := stage.contract size cap window
    apply cut_restart_mono rule.upper (u:=fun t => K (fun N => cut N u t))
    · intro t
      exact cut_nonnegative rule.rule (fun N h =>
        cut_nonnegative ((children N h).cut_law size cap t).1 (fun _ _ => nn _))
    exact fun a b le => rule.rule.mono (fun N h => ih N h le)

end ModularGame.Reserve
