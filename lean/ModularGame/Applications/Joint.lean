import ModularGame.Applications.FixedOrder
import ModularGame.Applications.Random

/-!
# Rejection sampling for a fixed order of insertions

Each node of the request tree records the number of old arcs traversed so far. A fresh
raw draw either accepts one of the indices or repeats the current request.
A cutoff charges unfinished runs as failures in the combined tail bound.
-/

open Finset
noncomputable section
namespace ModularGame.FixedOrder
open Matching Words

/-- A tree of integer requests with cumulative traversal length at every node. -/
inductive Experiment
  | finish (length : ℕ)
  | ask (k m : ℕ) (pos : 0 < m) (after : Fin m → Experiment)

namespace Experiment

def requests : Experiment → Requests
  | .finish _ => .stop
  | .ask _ m pos after => .choose m pos fun i => requests (after i)

/-- The average when a request for m possibilities returns one of them
uniformly. -/
def ideal (f : ℕ → ℝ) : Experiment → ℝ
  | .finish k => f k
  | .ask _ m _ after => (∑ i, ideal f (after i)) / (m : ℝ)

/-- The payoff after t raw draws. An unfinished run incurs payoff 1. -/
def charged (f : ℕ → ℝ) : ℕ → Experiment → ℝ
  | _, .finish k => f k
  | 0, .ask _ _ _ _ => 1
  | t+1, .ask k m pos after =>
    (1 - chance m)*charged f t (.ask k m pos after) +
      (∑ i, charged f t (after i))/(width m : ℝ)
termination_by t _ => t

theorem ideal_nn {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (q : Experiment) : 0 ≤ ideal f q := by
  induction q with
  | finish k => exact hf k
  | ask k m pos after ih =>
    rw [ideal]
    exact div_nonneg (sum_nonneg (fun i _ => ih i)) (by positivity)

/-- The raw experiment can add at most the timeout probability to
any nonnegative terminal payoff. -/
theorem charged_le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (t : ℕ) (q : Experiment) :
    charged f t q ≤ ideal f q + Words.failure t q.requests := by
  induction t generalizing q with
  | zero =>
    cases q with
    | finish k => simp [charged, requests, Words.failure, ideal]
    | ask k m pos after =>
      rw [charged, requests, Words.failure]
      exact le_add_of_nonneg_left (ideal_nn hf _)
  | succ t ih =>
    cases q with
    | finish k => simp [charged, requests, Words.failure, ideal]
    | ask k m pos after =>
      have stay := mul_le_mul_of_nonneg_left (ih (.ask k m pos after))
        (sub_nonneg.mpr (chance_bounds pos).2)
      have next := div_le_div_of_nonneg_right
        (sum_le_sum (s:=univ) (fun i _ => ih (after i))) (Nat.cast_nonneg (α:=ℝ) (width m))
      rw [charged]
      apply (add_le_add stay next).trans
      rw [requests, Words.failure, ideal, sum_add_distrib, add_div]
      have h : chance m * ((∑ i, ideal f (after i)) / (m:ℝ)) =
          (∑ i, ideal f (after i)) / (width m : ℝ) := by
        unfold chance
        have hm : (0:ℝ) < m := Nat.cast_pos.mpr pos
        have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (pos.trans_le (width_bounds pos).1)
        field_simp
      linarith only [h]

/-- Expected number of raw words drawn plus the old arcs actually
traversed by the time t words have been used or the run has stopped. -/
def total : ℕ → Experiment → ℝ
  | _, .finish k => k
  | 0, .ask k _ _ _ => k
  | t+1, .ask k m pos after =>
    1 + ((1 - chance m)*total t (.ask k m pos after) +
      (∑ i, total t (after i))/(width m : ℝ))
termination_by t _ => t

/-- The count at the current request is a lower bound for all possible
final traversal counts. -/
inductive Tracks : Experiment → ℕ → Prop
  | finish (k : ℕ) : Tracks (.finish k) k
  | ask {k m : ℕ} (pos : 0 < m) {after : Fin m → Experiment}
      (l : Fin m → ℕ) (mon : ∀ i, k ≤ l i) (children : ∀ i, Tracks (after i) (l i)) :
      Tracks (.ask k m pos after) k

theorem Tracks.le {q : Experiment} {k : ℕ} (h : Tracks q k) :
    (k:ℝ) ≤ ideal (fun j => j) q := by
  induction q generalizing k with
  | finish j => cases h; exact le_rfl
  | ask j m pos after ih =>
    cases h with
    | ask _ l mon children =>
      rw [ideal, le_div_iff₀ (by positivity : 0 < (m:ℝ))]
      have e : (j:ℝ) * m = ∑ _ : Fin m, (j:ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rw [e]
      refine sum_le_sum fun i _ => ?_
      exact (Nat.cast_le.mpr (mon i)).trans (ih i (children i))

/-- The expected cost at any cutoff is at most the ideal mean traversal
length plus two raw draws per remaining request. -/
theorem total_le {q : Experiment} {k r : ℕ} (h : Tracks q k)
    (bound : Bounded q.requests r) (t : ℕ) :
    total t q ≤ ideal (fun j => j) q + 2 * (r:ℝ) := by
  induction t generalizing q k r with
  | zero =>
    have e : total 0 q = k := by cases h <;> rw [total]
    rw [e]
    exact h.le.trans (le_add_of_nonneg_right (by positivity))
  | succ t ih =>
    cases h with
    | finish k => simp [total, ideal]
    | @ask k m pos after l mon children =>
      rw [requests] at bound
      cases bound with
      | @choose _ n _ _ rest =>
        obtain ⟨lo,hi⟩ := chance_bounds pos
        have stay := mul_le_mul_of_nonneg_left (ih (.ask pos l mon children) (.choose pos rest))
          (sub_nonneg.mpr hi)
        have next (i : Fin m) : total t (after i) ≤ ideal (fun j => j) (after i) + 2*(n:ℝ) := by
          exact ih (children i) (rest i)
        have pay := div_le_div_of_nonneg_right
          (sum_le_sum (s:=univ) (fun i _ => next i)) (Nat.cast_nonneg (α:=ℝ) (width m))
        rw [sum_add_distrib, add_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← div_mul_eq_mul_div] at pay
        rw [total]
        apply (add_le_add le_rfl (add_le_add stay pay)).trans
        rw [ideal, Nat.cast_add, Nat.cast_one]
        have e : chance m * ((∑ i, ideal (fun j => j) (after i)) / (m:ℝ)) =
            (∑ i, ideal (fun j => j) (after i)) / (width m:ℝ) := by
          unfold chance
          have hm : (0:ℝ) < m := Nat.cast_pos.mpr pos
          have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (pos.trans_le (width_bounds pos).1)
          field_simp
        unfold chance at *
        linarith only [lo,e]

end Experiment

section Pair
variable {G : Type*} [DecidableEq G] (H : Finset G)

/-- First index chooses the hole t. -/
def first : Fin H.card ≃ ↥H :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])

/-- Second index chooses s among the holes remaining after removing t. -/
def second (i : Fin H.card) : Fin (H.card - 1) ≃ ↥(H.erase (first H i).val) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem
    (first H i).property])

/-- The two array indices encode the ordered pair in the order (s,t)
used by the reflection. -/
def pick (a : Fin H.card × Fin (H.card - 1)) : ↥H.offDiag :=
  ⟨((second H a.1 a.2).val, (first H a.1).val),
    mem_offDiag.mpr ⟨(mem_erase.mp (second H a.1 a.2).property).2,
      (first H a.1).property, (mem_erase.mp (second H a.1 a.2).property).1⟩⟩

theorem pick_bijective : Function.Bijective (pick H) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
    offDiag_card, Nat.mul_sub, mul_one]⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have t := congrArg Prod.snd (congrArg Subtype.val e)
  have ik : i = k := (first H).injective (Subtype.ext t)
  subst k
  have s := congrArg Prod.fst (congrArg Subtype.val e)
  have jl : j = l := (second H i).injective (Subtype.ext s)
  subst l
  rfl

/-- Independent uniform choices of the two indices implement the
uniform law on distinct ordered holes. -/
theorem pick_mean (u : G × G → ℝ) :
    (∑ i, (∑ j, u (pick H (i,j)).val) / ((H.card-1:ℕ):ℝ)) / (H.card:ℝ) =
    (∑ p ∈ H.offDiag, u p) / (H.offDiag.card:ℝ) := by
  have line := (Equiv.ofBijective _ (pick_bijective H)).sum_comp
    (fun p : ↥H.offDiag => u p.val)
  rw [Fintype.sum_prod_type, sum_coe_sort H.offDiag u] at line
  have cards : H.offDiag.card = H.card * (H.card - 1) := by rw [offDiag_card, Nat.mul_sub, mul_one]
  rw [← sum_div, div_div, cards, Nat.cast_mul, mul_comm, ← line]
  rfl

end Pair

variable {I G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I]

/-- At each step choose t, then choose s from the remaining holes.
The numeric argument counts the traversals already incurred.
Insufficient holes can occur only for a malformed input schedule. -/
def sample (x : I → G) : List I → Matching I G → ℕ → Experiment
  | [], _, k => .finish k
  | i::L, M, k =>
    if h : 1 < M.holes.card then
      .ask k M.holes.card (by omega) fun a =>
        .ask k (M.holes.card-1) (by omega) fun b =>
          let p := (pick M.holes (a,b)).val
          sample x L (M.draw x i p) (k + M.toll x i p)
    else .finish k

omit [Fintype I] in
theorem tracks (x : I → G) (L : List I) (M : Matching I G) (k : ℕ) :
    Experiment.Tracks (sample x L M k) k := by
  induction L generalizing M k with
  | nil => exact .finish _
  | cons i L ih =>
    rw [sample]
    split
    · refine .ask _ (fun _ => k) (fun _ => le_rfl) fun a => ?_
      exact .ask _ (fun b => k + M.toll x i (pick M.holes (a,b)).val)
        (fun _ => Nat.le_add_right _ _) (fun _ => ih _ _)
    · exact .finish _

omit [Fintype I] in
/-- Each insertion requests two bounded integers, independently of
how many rejected words precede each accepted one. -/
theorem requests_bounded (x : I → G) (L : List I) (M : Matching I G) (k : ℕ) {r : ℕ}
    (len : L.length ≤ r) :
    Bounded (sample x L M k).requests (2*r) := by
  induction L generalizing M k r with
  | nil => exact .stop _
  | cons i L ih =>
    cases r with
    | zero => simp at len
    | succ r =>
      rw [sample, Nat.mul_succ]
      split
      · exact .choose _ fun _ => .choose _ fun _ => ih _ _ (by simpa using len)
      · exact .stop _

/-- Under the uniform law on accepted indices, the sampled payoff
agrees exactly with the average over the prescribed hole pairs. -/
theorem ideal_pay {M : Matching I G} {x : I → G} (size : Fintype.card I = Fintype.card G)
    (ok : M.Valid x) (L : List I) (nd : L.Nodup) (len : L.length + 1 = M.pending.card)
    (sub : ∀ i ∈ L, i ∈ M.pending) (f : ℕ → ℝ) (k : ℕ) :
    Experiment.ideal f (sample x L M k) = pay x L M (fun j => f (k+j)) := by
  induction L generalizing M k with
  | nil => simp [sample, Experiment.ideal, pay]
  | cons i L ih =>
    have two : 1 < M.holes.card := by
      rw [← ok.pending_holes size, ← len, List.length_cons]
      omega
    have hi := sub i (by simp)
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    rw [sample, dite_eq_left two, Experiment.ideal, pay, ← pick_mean]
    apply congrArg (· / (M.holes.card : ℝ))
    refine sum_congr rfl fun a _ => ?_
    rw [Experiment.ideal]
    apply congrArg (· / ((M.holes.card - 1 : ℕ) : ℝ))
    refine sum_congr rfl fun b _ => ?_
    have hp := (pick M.holes (a,b)).property
    have e := ih ((draw_exec ok (mem_pending.mp hi) hp).valid ok) nd
        (by rw [draw, pending_extend, card_erase_of_mem hi, ← len, List.length_cons,
                Nat.add_sub_cancel])
        (by
          intro j hj
          rw [draw, pending_extend, mem_erase]
          exact ⟨by rintro rfl; contradiction, sub j (by simp [hj])⟩)
        (k + M.toll x i (pick M.holes (a,b)).val)
    simpa only [Nat.add_assoc] using e

/-- Linear tests on the traversal count agree with the stepwise cost,
including a prefix that has already been traversed. -/
theorem pay_linear {M : Matching I G} {x : I → G} (size : Fintype.card I = Fintype.card G)
    (ok : M.Valid x) (L : List I) (nd : L.Nodup) (len : L.length + 1 = M.pending.card)
    (sub : ∀ i ∈ L, i ∈ M.pending) (k : ℕ) :
    pay x L M (fun j => ((k+j:ℕ):ℝ)) = (k:ℝ) + cost x L M := by
  induction L generalizing M k with
  | nil => simp [pay, cost]
  | cons i L ih =>
    have two : 1 < M.holes.card := by
      rw [← ok.pending_holes size, ← len, List.length_cons]
      omega
    have hi := sub i (by simp)
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have e (p : G × G) (hp : p ∈ M.holes.offDiag) :
        pay x L (M.draw x i p) (fun j => ((k+(M.toll x i p+j):ℕ):ℝ)) =
        (k:ℝ) + ((M.toll x i p:ℝ) + cost x L (M.draw x i p)) := by
      have step := ih ((draw_exec ok (mem_pending.mp hi) hp).valid ok) nd
        (by rw [draw, pending_extend, card_erase_of_mem hi, ← len, List.length_cons,
                Nat.add_sub_cancel])
        (by
          intro j hj
          rw [draw, pending_extend, mem_erase]
          exact ⟨by rintro rfl; contradiction, sub j (by simp [hj])⟩)
        (k + M.toll x i p)
      simpa only [Nat.add_assoc, Nat.cast_add, add_assoc] using step
    rw [pay, cost, sum_congr rfl e, sum_add_distrib, add_div, sum_const, nsmul_eq_mul,
      mul_comm (M.holes.offDiag.card : ℝ), mul_div_cancel_right₀ _ (pair_count_pos two).ne']

/-- At every cutoff in raw draws, the expected number of words drawn
plus the number of old arcs already traversed is at most 2n√n + 4n. -/
theorem joint_mean (size : Fintype.card I = Fintype.card G) (x : I → G)
    (L : List I) (nd : L.Nodup) (len : L.length + 1 = Fintype.card G) (t : ℕ) :
    let M := Matching.empty I G
    let n := Fintype.card G
    Experiment.total t (sample x L M 0) ≤ 2 * (n:ℝ) * √(n:ℝ) + 4 * (n:ℝ) := by
  intro M n
  have bound := requests_bounded x L M 0 (r:=n) (by unfold n; omega)
  apply (Experiment.total_le (tracks x L M 0) bound t).trans
  have ok : M.Valid x := Matching.empty_valid x
  have num : L.length + 1 = M.pending.card := by
    unfold M
    rw [empty_pending, card_univ, size, len]
  have sub : ∀ i ∈ L, i ∈ M.pending := by
    intro i _
    unfold M
    rw [empty_pending]
    exact mem_univ _
  rw [ideal_pay size ok L nd num sub, pay_linear size ok L nd num sub,
    Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat]
  exact add_le_add (bounds size x L nd len).1 (by linarith)

/-- Probability of taking more than 8n raw draws or traversing more than
5n√n old arcs, without any independence assumption between the events. -/
theorem joint_tail (size : Fintype.card I = Fintype.card G) (x : I → G)
    (L : List I) (nd : L.Nodup) (len : L.length + 1 = Fintype.card G) :
    let M := Matching.empty I G
    let n := Fintype.card G
    Experiment.charged (tailIndicator n) (8*n) (sample x L M 0) ≤
      Real.exp (-√(n:ℝ)) + (1/2:ℝ)^n := by
  intro M n
  have hf (k : ℕ) : 0 ≤ tailIndicator n k := by unfold tailIndicator; split <;> norm_num
  apply (Experiment.charged_le hf _ _).trans
  have bound := requests_bounded x L M 0 (r:=n) (by unfold n; omega)
  refine add_le_add ?_ (Words.eight bound)
  have e := ideal_pay size (Matching.empty_valid x) L nd
    (by rw [empty_pending, card_univ, size, len])
    (by intro i _; rw [empty_pending]; exact mem_univ _) (tailIndicator n) 0
  simp only [Nat.zero_add] at e
  exact e.trans_le (bounds size x L nd len).2

end ModularGame.FixedOrder
