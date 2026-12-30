import ModularGame.Packing
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Short intervals and a heavy sum

The bisection uses prefix counts. Its guarantee is stated for arbitrary
natural-valued scores. We also prove the formula for evaluating those
prefix counts from one table of pair sums in the cyclic algorithm.
-/
open Finset
noncomputable section
namespace ModularGame

/-- All indices in S have ordinary representatives in [a,a+w). -/
def Inside {T : Type*} (S : Finset T) (v : T → ℕ) (a w : ℕ) : Prop :=
  ∀ i ∈ S, a ≤ v i ∧ v i < a+w

variable {m n k w : ℕ}

def windowWidth (n m k : ℕ) := (n-1) / (m/k) + 1

theorem window_width (mn : m ≤ n) (km : k ≤ m) (pk : 0 < k) :
    0 < windowWidth n m k ∧ windowWidth n m k ≤ n ∧
    m * windowWidth n m k ≤ 4 * n * k := by
  have pq := Nat.div_pos km pk
  have qn := (Nat.div_le_self m k).trans mn
  have mq := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (m/k)) pk
  have mq' : m ≤ 2 * (m/k) * k := mq.le.trans (Nat.mul_le_mul_right _ (by omega))
  have wq : m/k * windowWidth n m k ≤ 2*n := by
    rw [windowWidth, Nat.mul_add, mul_one]
    have := Nat.mul_div_le (n-1) (m/k)
    omega
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · have := Nat.div_le_self (n-1) (m/k)
    unfold windowWidth
    omega
  · calc
      _ ≤ 2 * (m/k) * k * windowWidth n m k := Nat.mul_le_mul_right _ mq'
      _ = 2 * k * (m/k * windowWidth n m k) := by ring
      _ ≤ 2 * k * (2*n) := Nat.mul_le_mul_left _ wq
      _ = _ := by ring

theorem window_exists {T : Type*} (S : Finset T) (v : T → ℕ) (bounded : ∀ i ∈ S, v i < n)
    (card : S.card = m) (km : k ≤ m) (pk : 0 < k) :
    ∃ U ⊆ S, U.card = k ∧ ∃ a, Inside U v a (windowWidth n m k) := by
  let q := m/k
  let w := windowWidth n m k
  have pq : 0 < q := Nat.div_pos km pk
  have pw : 0 < w := Nat.succ_pos _
  have nq : n-1 < w*q := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((n-1)/q)) pq
  have hf : ∀ i ∈ S, v i / w ∈ range q := by
    intro i hi
    have := bounded i hi
    rw [mem_range, Nat.div_lt_iff_lt_mul pw, Nat.mul_comm q w]
    omega
  have hh : (range q).card • k ≤ (S.card : ℕ) := by
    rw [smul_eq_mul, card_range, card]
    exact Nat.div_mul_le_self m k
  obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hf
    (nonempty_range_iff.mpr pq.ne') hh
  obtain ⟨U, sub, cnt⟩ := exists_subset_card_eq hb
  refine ⟨U, sub.trans (filter_subset _ _), cnt, b*w, ?_⟩
  intro i hi
  have he : v i / w = b := (mem_filter.mp (sub hi)).2
  have lo := Nat.div_mul_le_self (v i) w
  have up := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (v i / w)) pw
  rw [he] at lo up
  rw [Nat.succ_mul] at up
  exact ⟨lo, up⟩

/-- Pad an interval of length 3w to a power of two. -/
def depth (w : ℕ) := Nat.log 2 (3*w) + 1

theorem pad (pw : 0 < w) : 3*w ≤ 2^depth w ∧ 2^depth w ≤ 6*w := by
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3*w)).le, ?_⟩
  have := Nat.pow_log_le_self 2 (x := 3*w) (by omega)
  rw [depth, pow_succ]
  omega

/-- Keep the denser half, breaking ties in favor of the left half. -/
def bisect (F : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | d+1 =>
      if F (a+2^d+2^d) - F (a+2^d) ≤ F (a+2^d) - F a
      then bisect F a d
      else bisect F (a+2^d) d

theorem bisect_bound (F : ℕ → ℕ) (a d : ℕ) :
    F (a + 2^d) - F a ≤ 2^d * (F (bisect F a d + 1) - F (bisect F a d)) := by
  induction d generalizing a with
  | zero => simp [bisect]
  | succ d ih =>
    rw [bisect, pow_succ, Nat.mul_two, ← Nat.add_assoc, Nat.add_mul]
    split
    · specialize ih a
      omega
    · specialize ih (a+2^d)
      omega

variable {T : Type*}

def cumulative (S : Finset T) (score : T → ℕ) (z : ℕ) :=
  (S.filter fun a => score a < z).card

theorem successive (S : Finset T) (score : T → ℕ) (h : ℕ) :
    cumulative S score (h+1) - cumulative S score h = (S.filter fun a => score a = h).card := by
  have eq := card_filter_add_card_filter_not (s := S.filter fun a => score a < h+1)
    (fun a => score a < h)
  have he : (fun a => score a < h+1 ∧ score a < h) = (fun a => score a < h) := by
    funext a
    apply propext
    omega
  have hn : (fun a => score a < h+1 ∧ ¬score a < h) = (fun a => score a = h) := by
    funext a
    apply propext
    omega
  simp only [filter_filter, he, hn] at eq
  unfold cumulative
  omega

theorem heavy_bound (S : Finset T) (score : T → ℕ) (a d : ℕ) (span : Inside S score a (2^d)) :
    S.card ≤ 2^d * (S.filter fun t => score t = bisect (cumulative S score) a d).card := by
  have lo : cumulative S score a = 0 := by
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun t ht => not_lt.mpr (span t ht).1
  have up : cumulative S score (a+2^d) = S.card := by
    rw [cumulative, filter_eq_self.mpr fun t ht => (span t ht).2]
  have h := bisect_bound (cumulative S score) a d
  rwa [lo, up, Nat.sub_zero, successive] at h

variable {I G : Type*}

def scoreBy (v : I → ℕ) (u : G → ℕ) (a : Triple I G) := v a.1 + u a.2.1 + u a.2.2

def pairCumulative (u : G → ℕ) (P : Finset G) (z : ℕ) :=
  cumulative P.offDiag (fun p => u p.1 + u p.2) z

/-- Prefix counts for triple sums reduce to |C| lookups in the pair table.
Natural subtraction handles a negative threshold by returning zero. -/
theorem prefix_formula (C : Finset I) (P : Finset G) (v : I → ℕ) (u : G → ℕ) (z : ℕ) :
    cumulative (C ×ˢ P.offDiag) (scoreBy v u) z =
      ∑ i ∈ C, pairCumulative u P (z - v i) := by
  rw [cumulative, card_filter, sum_product]
  apply sum_congr rfl
  intro i _
  rw [pairCumulative, cumulative, card_filter]
  apply sum_congr rfl
  intro p _
  simp only [scoreBy]
  simp only [show v i + u p.1 + u p.2 < z ↔ u p.1 + u p.2 < z - v i by omega]

theorem score_span {a b : ℕ} {C : Finset I} {P : Finset G} {v : I → ℕ} {u : G → ℕ}
    (pw : 0 < w) (hc : Inside C v a w) (hp : Inside P u b w) :
    Inside (C ×ˢ P.offDiag) (scoreBy v u) (a+b+b) (2^depth w) := by
  intro t ht
  obtain ⟨hi, hst⟩ := mem_product.mp ht
  obtain ⟨hs, ht', _⟩ := mem_offDiag.mp hst
  obtain ⟨_, _⟩ := hc t.1 hi
  obtain ⟨_, _⟩ := hp t.2.1 hs
  obtain ⟨_, _⟩ := hp t.2.2 ht'
  have := (pad pw).1
  unfold scoreBy
  omega

/-- Summing ordinary representatives refines equality in the cyclic group. -/
theorem zmod_common [NeZero n] (x : I → ZMod n) (y : ℕ) :
    Common x (y : ZMod n) (fun a => scoreBy (fun i => (x i).val) ZMod.val a = y) := by
  intro a ha
  change scoreBy _ _ _ = y at ha
  rw [← ha]
  simp [scoreBy]

end ModularGame
