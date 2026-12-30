import ModularGame.Blend.Blocks
import Mathlib.Data.Nat.Log

/-!
# Balanced rounding on a permutation

Choose a single coefficient per dyadic block and compress the fractional
coefficients over the rationals. A logarithmic number of refinements
leaves at most d fractional sources and O(d log n) crossings.
-/
open Finset
noncomputable section
namespace ModularGame.Blend
variable {G K : Type*} [DecidableEq G] [Fintype G] [Fintype K]
  {π : Equiv.Perm G} {L : Line π} {w : ℕ} {u : G → ℚ}

namespace Line

omit [DecidableEq G] [Fintype K] in
theorem weighted (L : Line π) (w : ℕ) (F : G → K → ℚ) (A : Finset ℕ)
    (u : G → ℚ) (a : ℕ → ℚ) (value : ∀ j ∈ A, ∀ i, L.part w i = j → u i = a j) :
    (∑ j ∈ A, a j • ∑ i ∈ L.chunk w j, F i) =
      ∑ i ∈ univ.filter (fun i => L.part w i ∈ A), u i • F i := by
  rw [← sum_fiberwise_eq_sum_filter]
  apply sum_congr rfl
  intro j hj
  rw [smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [value j hj i (mem_filter.mp hi).2]

omit [DecidableEq G] in
theorem flatten (flat : L.Flat w u) (box : ∀ i, InBox (u i)) (F : G → K → ℚ) :
    ∃ v : G → ℚ, (∀ i, InBox (v i)) ∧ L.Flat w v ∧
      (∀ i, L.part w i ∉ L.active w u → v i = u i) ∧
      (∑ i, v i • F i) = ∑ i, u i • F i ∧
      (L.active w v).card ≤ Fintype.card K := by
  let A := L.active w u
  have lift : ∀ j, ∃ t, ∀ i, L.part w i = j → u i = t := by
    intro j
    by_cases h : ∃ i, L.part w i = j
    · obtain ⟨i, rfl⟩ := h
      exact ⟨u i, fun k e => flat k i e⟩
    exact ⟨0,fun i e => (h ⟨i,e⟩).elim⟩
  choose a ha using lift
  have box' (j : ℕ) (hj : j ∈ A) : InBox (a j) := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    rw [← ha _ i rfl]
    exact box i
  obtain ⟨b, hb, same, few⟩ := compress A (fun j => ∑ i ∈ L.chunk w j, F i) a box'
  let v (i : G) := if L.part w i ∈ A then b (L.part w i) else u i
  have fix (i : G) (h : L.part w i ∉ A) : v i = u i := ite_eq_right h
  have new (j : ℕ) (hj : j ∈ A) (i : G) (e : L.part w i = j) : v i = b j := by
    simp [v, e, hj]
  refine ⟨v, ?_, ?_, fix, ?_, ?_⟩
  · intro i
    by_cases h : L.part w i ∈ A
    · rw [new _ h _ rfl]
      exact hb _ h
    · rw [fix _ h]
      exact box i
  · intro i k e
    unfold v
    rw [flat i k e, e]
  · have ea := L.weighted w F A u a (fun j _ => ha j)
    have eb := L.weighted w F A v b new
    rw [ea, eb] at same
    have rest : (∑ i ∈ univ.filter (fun i => L.part w i ∉ A), v i • F i) =
        ∑ i ∈ univ.filter (fun i => L.part w i ∉ A), u i • F i := by
      exact sum_congr rfl fun i hi => by rw [fix _ (mem_filter.mp hi).2]
    rw [← sum_filter_add_sum_filter_not univ (fun i => L.part w i ∈ A) (fun i => v i • F i),
      ← sum_filter_add_sum_filter_not univ (fun i => L.part w i ∈ A) (fun i => u i • F i),
      same, rest]
  · refine (card_le_card ?_).trans few
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hv := (mem_filter.mp hi).2
    have mem : L.part w i ∈ A := by
      by_contra hn
      rw [fix _ hn] at hv
      exact hn ((flat.active_iff i).mpr hv)
    exact mem_filter.mpr ⟨mem, by rwa [new _ mem _ rfl] at hv⟩

/-- Each refinement operates on at most twice the dimension in active
blocks and preserves the exact vector of weighted sums. -/
inductive Rounded (L : Line π) (F : G → K → ℚ) : ℕ → (G → ℚ) → (G → ℚ) → Prop
  | leaf (u : G → ℚ) : Rounded L F 0 u u
  | step {k : ℕ} {u v z : G → ℚ}
      (small : (L.active (2^k) u).card ≤ 2*Fintype.card K)
      (box : ∀ i, InBox (v i)) (flat : L.Flat (2^k) v)
      (fixed : ∀ i, L.part (2^k) i ∉ L.active (2^k) u → v i = u i)
      (same : (∑ i, v i • F i) = ∑ i, u i • F i)
      (few : (L.active (2^k) v).card ≤ Fintype.card K)
      (rest : Rounded L F k v z) : Rounded L F (k+1) u z

theorem refine_weights (L : Line π) (F : G → K → ℚ) (k : ℕ) (u : G → ℚ)
    (box : ∀ i, InBox (u i)) (flat : L.Flat (2^k) u)
    (few : (L.active (2^k) u).card ≤ Fintype.card K) :
    ∃ z, L.Rounded F k u z ∧ (∀ i, InBox (z i)) ∧
      (∑ i, z i • F i) = ∑ i, u i • F i ∧
      (partials z).card ≤ Fintype.card K ∧
      (cut π (ones z)).card ≤ (cut π (ones u)).card + 4*Fintype.card K*k := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, active_last] at few
    exact ⟨u, .leaf _, box, rfl, few, by simp⟩
  | succ k ih =>
    rw [pow_succ'] at flat few
    have small := (L.active_half (2^k) u).trans (Nat.mul_le_mul_left _ few)
    obtain ⟨v, bound, flat', fixed, same, few'⟩ := flatten flat.half box F
    obtain ⟨z, rest, limits, he, finish, cross⟩ := ih v bound flat' few'
    have h := cut_step (by positivity) flat.half flat' fixed
    refine ⟨z, .step small bound flat' fixed same few' rest,
      limits, he.trans same, finish, ?_⟩
    rw [Nat.mul_succ]
    omega

end Line

def depth (n : ℕ) := Nat.log 2 n + 1

theorem balanced (π : Equiv.Perm G) (F : G → K → ℚ) (d : 0 < Fintype.card K)
    (a : ℚ) (box : InBox a) :
    ∃ (L : Line π) (z : G → ℚ),
      L.Rounded F (depth (Fintype.card G)) (fun _ => a) z ∧ (∀ i, InBox (z i)) ∧
      (∑ i, z i • F i) = a • ∑ i, F i ∧
      (partials z).card ≤ Fintype.card K ∧
      (cut π (ones z)).card ≤ 4*Fintype.card K*depth (Fintype.card G) := by
  obtain ⟨L⟩ := line_exists π
  let k := depth (Fintype.card G)
  have part (i : G) : L.part (2^k) i = 0 :=
    Nat.div_eq_of_lt ((L.bounded i).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
  have small : (L.active (2^k) (fun _ => a)).card ≤ Fintype.card K := by
    have sub : L.active (2^k) (fun _ => a) ⊆ {0} := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_singleton.mpr (part i)
    exact (card_le_card sub).trans (by simpa using (show 1 ≤ Fintype.card K from d))
  obtain ⟨z, run, bounds, eq, few, cost⟩ :=
    L.refine_weights F k (fun _ => a) (fun _ => box) (fun _ _ _ => rfl) small
  have base : cut π (ones (fun _ => a)) = ∅ := by
    by_cases h : a = 1 <;> simp [ones,cut,h]
  rw [base, card_empty, zero_add] at cost
  exact ⟨L,z,run,bounds,eq.trans smul_sum.symm,few,cost⟩

end ModularGame.Blend
