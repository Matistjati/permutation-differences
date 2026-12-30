module

public import ModularGame.Execution
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform ordered hole pairs

The expectation is represented by exact finite averages. The recursive
judgment allows adaptive choices of the next unused occurrence. Every arc
counted in these averages belongs to the actual trace of the corresponding
insertion (see `Trace.length_eq`).
-/

open Finset
noncomputable section
namespace ModularGame
namespace Matching
variable {I G : Type*} [AddCommGroup G]
variable {M : Matching I G} {x : I → G} {i : I} {p : G × G}

def toll (M : Matching I G) (x : I → G) (i : I) (p : G × G) : ℕ :=
  (M.path x (x i + p.1 + p.2) p.1).card

theorem toll_le : M.toll x i p ≤ M.used.card := card_le_card path_subset

variable [Fintype G] [DecidableEq G]

/-- For a fixed label, sending (s,t) to (x+s+t,s) is injective. For each
first coordinate the resulting paths use at most the current number of arcs. -/
theorem toll_sum_le (ok : M.Valid x) (i : I) :
    ∑ p ∈ M.holes.offDiag, M.toll x i p ≤ Fintype.card G * M.used.card := by
  let f (p : G × G) := (x i + p.1 + p.2, p.1)
  have inj : Set.InjOn f ↑M.holes.offDiag := by
    rintro ⟨s,t⟩ _ ⟨s',t'⟩ _ e
    simp [f] at e
    obtain ⟨e, rfl⟩ := e
    rw [add_left_cancel e]
  have sub : M.holes.offDiag.image f ⊆ (univ ×ˢ M.holes) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_univ _, (mem_offDiag.mp hp).1⟩
  let cost (q : G × G) := (M.path x q.1 q.2).card
  calc
    _ = ∑ q ∈ M.holes.offDiag.image f, cost q := (sum_image inj).symm
    _ ≤ ∑ q ∈ univ ×ˢ M.holes, cost q :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ h : G, ∑ s ∈ M.holes, (M.path x h s).card := sum_product _ _ _
    _ ≤ ∑ _h : G, M.used.card := sum_le_sum fun h _ =>
      sum_path_le ok h M.holes id (fun _ hs => mem_holes.mp hs) (Set.injOn_id _)
    _ = _ := by simp

omit [AddCommGroup G] in
theorem pair_count (M : Matching I G) :
    M.holes.offDiag.card = M.holes.card * (M.holes.card - 1) := by
  rw [offDiag_card, Nat.mul_sub, mul_one]

def meanToll (M : Matching I G) (x : I → G) (i : I) : ℝ :=
  (∑ p ∈ M.holes.offDiag, (M.toll x i p : ℝ)) / M.holes.offDiag.card

omit [AddCommGroup G] in
theorem pair_count_pos (two : 1 < M.holes.card) : 0 < (M.holes.offDiag.card : ℝ) := by
  have pos : 0 < M.holes.card - 1 := by omega
  rw [pair_count]
  positivity

theorem mean_le_used (x : I → G) (i : I) (two : 1 < M.holes.card) :
    M.meanToll x i ≤ M.used.card := by
  rw [meanToll, div_le_iff₀ (pair_count_pos two)]
  calc
    _ ≤ ∑ _p ∈ M.holes.offDiag, (M.used.card : ℝ) := by
      exact sum_le_sum fun _ _ => Nat.cast_le.mpr toll_le
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem mean_le_quotient (ok : M.Valid x) (i : I) (two : 1 < M.holes.card) :
    M.meanToll x i ≤ (Fintype.card G : ℝ) * M.used.card /
      (M.holes.card * ((M.holes.card : ℝ) - 1)) := by
  have e : (M.holes.offDiag.card : ℝ) =
      (M.holes.card * ((M.holes.card : ℝ) - 1)) := by
    rw [pair_count, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← e, meanToll]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast toll_sum_le ok i

end Matching

/-- An upper envelope on the total remaining expected work, with cutoff r. -/
def budget (n r m : ℕ) : ℝ :=
  (n : ℝ) * (min m r : ℕ) + (n : ℝ)^2 / r - (n : ℝ)^2 / (max m r : ℕ)

theorem budget_lo {n r m : ℕ} (hm : m ≤ r) : budget n r m = (n : ℝ) * m := by
  rw [budget, min_eq_left hm, max_eq_right hm]
  ring

theorem budget_step {n r m : ℕ} (two : 1 < m) (hr : 0 < r) :
    budget n r m - budget n r (m-1) =
      if m ≤ r then (n : ℝ) else (n : ℝ)^2 / (m * ((m : ℝ) - 1)) := by
  split
  next h =>
    rw [budget_lo h, budget_lo (by omega : m-1 ≤ r), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  next h =>
    have hm : r ≤ m - 1 := by omega
    rw [budget, budget, min_eq_right hm, max_eq_left hm, min_eq_right (by omega : r ≤ m),
      max_eq_left (by omega : r ≤ m), Nat.cast_sub (by omega), Nat.cast_one]
    have pm : 0 < (m : ℝ) := by positivity
    have pm' : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast two)
    field_simp
    ring

/-- A natural cutoff avoids having to bound the one summand straddling √n. -/
theorem budget_upper (n m : ℕ) (hn : 0 < n) :
    budget n n.sqrt m ≤ 3 * (n : ℝ) * √(n : ℝ) := by
  have hp := Nat.sqrt_pos.mpr hn
  have hpr : 0 < (n.sqrt : ℝ) := by positivity
  have hm : (min m n.sqrt : ℕ) ≤ (n.sqrt : ℝ) := by exact_mod_cast min_le_right _ _
  have s1 : (n.sqrt : ℝ)^2 ≤ (n : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have s2 : (n : ℝ) < ((n.sqrt : ℝ) + 1)^2 := by
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt n
  have h1 : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast hp
  have t := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have h2 := Real.sqrt_nonneg (n : ℝ)
  have a : (n.sqrt : ℝ) ≤ √(n : ℝ) := by nlinarith
  have b : √(n : ℝ) ≤ 2 * n.sqrt := by nlinarith
  have c : (n : ℝ)^2 / n.sqrt ≤ 2 * (n : ℝ) * √(n : ℝ) := by
    rw [div_le_iff₀ hpr]
    calc
      _ = (n : ℝ) * √(n : ℝ) * √(n : ℝ) := by rw [mul_assoc, ← sq, t]; ring
      _ ≤ (n : ℝ) * √(n : ℝ) * (2 * n.sqrt) :=
        mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  have hnm := mul_le_mul_of_nonneg_left (hm.trans a) (Nat.cast_nonneg (α := ℝ) n)
  rw [budget]
  have hnn : 0 ≤ (n : ℝ)^2 / (max m n.sqrt : ℕ) := by positivity
  linarith


namespace Matching
variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {M : Matching I G} {x : I → G} {i : I} {p : G × G}

theorem mean_step (ok : M.Valid x) (i : I) (two : 1 < M.holes.card)
    (r : ℕ) (hr : 0 < r) :
    M.meanToll x i ≤ budget (Fintype.card G) r M.holes.card -
      budget (Fintype.card G) r (M.holes.card - 1) := by
  rw [budget_step two hr]
  split
  · exact (mean_le_used x i two).trans (Nat.cast_le.mpr ok.card_used_le)
  · refine (mean_le_quotient ok i two).trans ?_
    have hp : (1 : ℝ) < M.holes.card := by exact_mod_cast two
    refine div_le_div_of_nonneg_right ?_ (by have := sub_pos.mpr hp; positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ok.card_used_le) (by positivity)

variable [DecidableEq I]

def draw (M : Matching I G) (x : I → G) (i : I) (p : G × G) : Matching I G :=
  M.extend x (x i + p.1 + p.2) p.1 p.2 i

theorem draw_exec (ok : M.Valid x) (hi : i ∉ M.used) (hp : p ∈ M.holes.offDiag) :
    Exec x M (M.draw x i p) (M.toll x i p) := by
  obtain ⟨hs, ht, hst⟩ := mem_offDiag.mp hp
  exact Exec.one ok (mem_holes.mp hs) (mem_holes.mp ht) hst hi rfl

theorem draw_holes (ok : M.Valid x) (hi : i ∉ M.used) (hp : p ∈ M.holes.offDiag) :
    (M.draw x i p).holes.card = M.holes.card - 1 := by
  rw [((draw_exec ok hi hp).valid ok).card_holes, draw, extend_used, card_insert_of_notMem hi,
    ok.card_holes]
  omega

variable [Fintype I]

/-- Every internal node chooses a pending occurrence and samples a uniform
ordered pair of distinct holes. Its real annotation is the finite average
of the immediate work plus each child's annotation. Leaves have one label
left, to be paired with the unique unused source and destination. -/
inductive Plan (x : I → G) : Matching I G → ℝ → Prop
  | leaf {M : Matching I G} (one : M.pending.card = 1) : Plan x M 0
  | node {M : Matching I G} {i : I} (two : 1 < M.holes.card) (hi : i ∈ M.pending)
      {c : G × G → ℝ}
      (children : ∀ p ∈ M.holes.offDiag, Plan x (M.draw x i p) (c p)) :
      Plan x M ((∑ p ∈ M.holes.offDiag, ((M.toll x i p : ℝ) + c p)) /
        M.holes.offDiag.card)

/-- The average tree is realizable. -/
theorem plan_exists {M : Matching I G} (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) (pos : 0 < M.pending.card) :
    ∃ c, Plan x M c := by
  by_cases two : 1 < M.pending.card
  · obtain ⟨i, hi⟩ := card_pos.mp pos
    have hh : 1 < M.holes.card := by rw [← ok.pending_holes card]; exact two
    have sub : ∀ p, ∃ c, p ∈ M.holes.offDiag → Plan x (M.draw x i p) c := by
      intro p
      by_cases hp : p ∈ M.holes.offDiag
      · have next := (draw_exec ok (mem_pending.mp hi) hp).valid ok
        have shrink : (M.draw x i p).pending.card = M.pending.card - 1 := by
          rw [draw, pending_extend, card_erase_of_mem hi]
        obtain ⟨c, hc⟩ := plan_exists next card (by rw [shrink]; omega)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => (hp h).elim⟩
    choose c hc using sub
    exact ⟨_, .node hh hi hc⟩
  · exact ⟨0, .leaf (by omega)⟩
termination_by M.pending.card
decreasing_by rw [shrink]; omega

/-- State-dependent induction, without any independence assumption about
past choices or about the choice of the next unused occurrence. -/
theorem Plan.bound_final {c : ℝ} (plan : Plan x M c) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) (r : ℕ) (hr : 0 < r) :
    c ≤ budget (Fintype.card G) r M.holes.card - Fintype.card G := by
  induction plan with
  | @leaf M one =>
    rw [← ok.pending_holes card, one, budget_lo (by omega : 1 ≤ r)]
    simp
  | @node M i two hi c _ ih =>
    let b := budget (Fintype.card G) r (M.holes.card - 1) - Fintype.card G
    have bound : ∀ p ∈ M.holes.offDiag, c p ≤ b := by
      intro p hp
      have step := draw_exec ok (mem_pending.mp hi) hp
      have h := ih p hp (step.valid ok)
      rw [draw_holes ok (mem_pending.mp hi) hp] at h
      exact h
    have hpos := pair_count_pos two
    have havg : (∑ p ∈ M.holes.offDiag, c p) / M.holes.offDiag.card ≤ b := by
      rw [div_le_iff₀ hpos]
      simpa only [nsmul_eq_mul, mul_comm b] using sum_le_card_nsmul _ _ _ bound
    rw [sum_add_distrib, add_div]
    exact (add_le_add (mean_step ok i two r hr) havg).trans
      (le_of_eq (by unfold b; ring))

theorem Plan.bound {c : ℝ} (plan : Plan x M c) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) (r : ℕ) (hr : 0 < r) :
    c ≤ budget (Fintype.card G) r M.holes.card :=
  (plan.bound_final ok card r hr).trans (sub_le_self _ (Nat.cast_nonneg _))

/-- The expected number of successful lookups is bounded for *every* such
adaptive plan. -/
theorem Plan.expected_le {c : ℝ} (plan : Plan x M c) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) :
    c ≤ 3 * (Fintype.card G : ℝ) * √(Fintype.card G : ℝ) :=
  (plan.bound ok card _ (Nat.sqrt_pos.mpr Fintype.card_pos)).trans
    (budget_upper _ _ Fintype.card_pos)

end Matching

/-- The randomized theorem specialized to a cyclic input of length n. -/
theorem random_bound {n : ℕ} [NeZero n] (x : Fin n → ZMod n) :
    (∃ c, (Matching.empty (Fin n) (ZMod n)).Plan x c) ∧
    ∀ c, (Matching.empty (Fin n) (ZMod n)).Plan x c → c ≤ 3 * (n : ℝ) * √(n : ℝ) := by
  have hc : Fintype.card (Fin n) = Fintype.card (ZMod n) := by rw [Fintype.card_fin, ZMod.card]
  constructor
  · apply Matching.plan_exists (Matching.empty_valid x) hc
    rw [Matching.empty_pending, card_univ, Fintype.card_fin]
    exact NeZero.pos n
  · intro c plan
    simpa [ZMod.card] using plan.expected_le (Matching.empty_valid x) hc

end ModularGame
