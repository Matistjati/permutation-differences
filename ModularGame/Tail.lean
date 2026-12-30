module

public import ModularGame.Random
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# An exponential tail for the random ordered-pair algorithm

Average evaluates a terminal payoff as a finite average over the tree of
all possible ordered pairs. The choice of label may depend on the path
through the tree. The bound is on successful lookups, excluding sampling.
-/
open Finset
noncomputable section
namespace ModularGame

theorem residual_upper (n m : ℕ) :
    budget n (n.sqrt+1) m - n ≤ 2 * (n:ℝ) * √(n:ℝ) := by
  have hm : (min m (n.sqrt+1) : ℕ) ≤ ((n.sqrt:ℝ)+1) := by
    exact_mod_cast min_le_right _ _
  have s1 : (n.sqrt:ℝ)^2 ≤ (n:ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have s2 : (n:ℝ) < ((n.sqrt:ℝ)+1)^2 := by
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt n
  have t := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have h2 := Real.sqrt_nonneg (n:ℝ)
  have a : (n.sqrt:ℝ) ≤ √(n:ℝ) := by nlinarith
  have b : √(n:ℝ) ≤ (n.sqrt:ℝ)+1 := by nlinarith
  have c : (n:ℝ)^2 / (n.sqrt+1 : ℕ) ≤ (n:ℝ) * √(n:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = (n:ℝ) * √(n:ℝ) * √(n:ℝ) := by rw [mul_assoc, ← sq, t]; ring
      _ ≤ (n:ℝ) * √(n:ℝ) * ((n.sqrt:ℝ)+1) :=
        mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by push_cast; ring
  have hnm := mul_le_mul_of_nonneg_left (hm.trans (add_le_add_left a 1)) (Nat.cast_nonneg (α:=ℝ) n)
  rw [budget]
  have hnn : 0 ≤ (n:ℝ)^2 / (max m (n.sqrt+1) : ℕ) := by positivity
  linarith

theorem exp_linear {y : ℝ} (hy : 0 ≤ y) (le : y ≤ 1) :
    Real.exp y ≤ 1 + 2*y := by
  have h := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ))
    hy (sub_nonneg.mpr le) (by ring)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero,Real.exp_zero] at h
  linarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hy]

namespace Matching
variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {x : I → G} {M : Matching I G} {i : I} {a z : ℝ}

theorem mean_exp (ok : M.Valid x) (two : 1 < M.holes.card)
    {c : G × G → ℝ} (bound : ∀ p ∈ M.holes.offDiag,
      c p ≤ Real.exp (a + (M.toll x i p : ℝ) / Fintype.card G)) :
    (∑ p ∈ M.holes.offDiag, c p) / M.holes.offDiag.card ≤
      Real.exp (a + 2 * M.meanToll x i / Fintype.card G) := by
  have np : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have qp := pair_count_pos two
  have term (p : G × G) (hp : p ∈ M.holes.offDiag) :
      c p ≤ Real.exp a *
        (1 + 2 * ((M.toll x i p : ℝ) / Fintype.card G)) := by
    apply (bound p hp).trans
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    apply exp_linear (by positivity)
    rw [div_le_iff₀ np,one_mul]
    exact Nat.cast_le.mpr (toll_le.trans ok.card_used_le)
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _))
  rw [div_le_iff₀ qp]
  apply (sum_le_sum term).trans
  unfold meanToll
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply le_of_eq
  field_simp
  ring

variable [DecidableEq I] [Fintype I]

theorem Plan.expected_two (plan : Plan x M z) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) :
    z ≤ 2 * (Fintype.card G:ℝ) * √(Fintype.card G:ℝ) :=
  (plan.bound_final ok card _ (Nat.succ_pos _)).trans (residual_upper _ _)

/-- Finite average of a terminal payoff depending on the total work. -/
inductive Average (x : I → G) : Matching I G → (ℕ → ℝ) → ℝ → Prop
  | leaf {M : Matching I G} (one : M.pending.card = 1) (f : ℕ → ℝ) :
      Average x M f (f 0)
  | node {M : Matching I G} {i : I} {f : ℕ → ℝ} (two : 1 < M.holes.card)
      (hi : i ∈ M.pending) {c : G × G → ℝ}
      (children : ∀ p ∈ M.holes.offDiag,
        Average x (M.draw x i p) (fun k => f (M.toll x i p + k)) (c p)) :
      Average x M f ((∑ p ∈ M.holes.offDiag, c p) / M.holes.offDiag.card)

theorem average_exists (ok : M.Valid x) (card : Fintype.card I = Fintype.card G)
    (pos : 0 < M.pending.card) (f : ℕ → ℝ) : ∃ z, Average x M f z := by
  obtain ⟨_,plan⟩ := plan_exists ok card pos
  clear ok pos
  induction plan generalizing f with
  | leaf one => exact ⟨_,.leaf one f⟩
  | @node M i two hi c _ ih =>
    have child : ∀ p, ∃ d, p ∈ M.holes.offDiag →
        Average x (M.draw x i p) (fun k => f (M.toll x i p + k)) d := by
      intro p
      by_cases hp : p ∈ M.holes.offDiag
      · obtain ⟨d,h⟩ := ih p hp (fun k => f (M.toll x i p + k))
        exact ⟨d,fun _ => h⟩
      · exact ⟨0,fun h => (hp h).elim⟩
    choose d hd using child
    exact ⟨_,.node two hi hd⟩

theorem Average.exp_bound {f : ℕ → ℝ} (avg : Average x M f z) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) (r : ℕ) (hr : 0 < r)
    (goal : ∀ k, f k ≤ Real.exp (a + (k:ℝ) / Fintype.card G)) :
    z ≤ Real.exp (a + 2 * (budget (Fintype.card G) r M.holes.card - Fintype.card G)
      / Fintype.card G) := by
  induction avg generalizing a with
  | @leaf M one f =>
    rw [← ok.pending_holes card,one,budget_lo (by omega : 1 ≤ r)]
    simpa using goal 0
  | @node M i f two hi c _ ih =>
    let n := Fintype.card G
    let b := budget n r (M.holes.card - 1) - n
    have children (p : G × G) (hp : p ∈ M.holes.offDiag) :
        c p ≤ Real.exp ((a + 2*b/n) + (M.toll x i p : ℝ)/n) := by
      have valid := (draw_exec ok (mem_pending.mp hi) hp).valid ok
      have step (k : ℕ) : f (M.toll x i p + k) ≤
          Real.exp ((a + (M.toll x i p:ℝ)/n) + (k:ℝ)/n) := by
        simpa only [n,Nat.cast_add,add_div,add_assoc] using goal (M.toll x i p + k)
      have bound := ih p hp valid step
      rw [draw_holes ok (mem_pending.mp hi) hp] at bound
      exact bound.trans (le_of_eq (by unfold b n; congr 1; ring))
    apply (mean_exp ok two children).trans
    apply Real.exp_le_exp.mpr
    rw [add_assoc, ← add_div, ← mul_add]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold b n
    linarith [mean_step ok i two r hr]

def tailIndicator (n k : ℕ) : ℝ := if 5 * (n:ℝ) * √(n:ℝ) < k then 1 else 0

/-- The probability of more than 5n√n successful lookups, as an
exact finite average. The next label may be chosen adaptively. -/
theorem Average.tail (avg : Average x M (tailIndicator (Fintype.card G)) z)
    (ok : M.Valid x) (card : Fintype.card I = Fintype.card G) :
    z ≤ Real.exp (-√(Fintype.card G:ℝ)) := by
  let n := Fintype.card G
  have pos : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos
  have point (k : ℕ) :
      tailIndicator n k ≤ Real.exp (-5 * √(n:ℝ) + (k:ℝ)/n) := by
    unfold tailIndicator
    split
    next large =>
      rw [← Real.exp_zero, Real.exp_le_exp]
      have h : 5 * √(n:ℝ) ≤ (k:ℝ)/n := by
        rw [le_div_iff₀ pos]
        linarith
      linarith
    next => exact Real.exp_nonneg _
  apply (avg.exp_bound ok card (n.sqrt+1) (Nat.succ_pos _) point).trans
  apply Real.exp_le_exp.mpr
  have h : 2 * (budget n (n.sqrt+1) M.holes.card - n) / n ≤ 4 * √(n:ℝ) := by
    rw [div_le_iff₀ pos]
    linarith [residual_upper n M.holes.card]
  unfold n at *
  linarith

end Matching

/-- Both the expectation bound and the tail bound for a cyclic input.
Each class of decision trees is nonempty. -/
theorem random_tail {n : ℕ} [NeZero n] (x : Fin n → ZMod n) :
    let E := Matching.empty (Fin n) (ZMod n)
    (∃ z, E.Plan x z) ∧ (∀ z, E.Plan x z → z ≤ 2 * (n:ℝ) * √(n:ℝ)) ∧
    (∃ z, E.Average x (Matching.tailIndicator n) z) ∧
    ∀ z, E.Average x (Matching.tailIndicator n) z → z ≤ Real.exp (-√(n:ℝ)) := by
  intro E
  have card : Fintype.card (Fin n) = Fintype.card (ZMod n) := by rw [Fintype.card_fin,ZMod.card]
  have pos : 0 < E.pending.card := by
    rw [Matching.empty_pending,card_univ,Fintype.card_fin]
    exact NeZero.pos n
  have ok := Matching.empty_valid x
  refine ⟨Matching.plan_exists ok card pos,?_,Matching.average_exists ok card pos _,?_⟩
  · intro z plan
    simpa [ZMod.card] using plan.expected_two ok card
  · intro z avg
    have e : E.Average x (Matching.tailIndicator (Fintype.card (ZMod n))) z := by
      simpa only [ZMod.card] using avg
    simpa [ZMod.card] using e.tail ok card

end ModularGame
