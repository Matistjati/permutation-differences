import ModularGame.Lower.Shuffle
import Mathlib.Data.List.FinRange

/-!
# Explicit ordered and shorter-orientation examples

There are m+1 occurrences. The first m alternate between zero and one,
and the last balances the sum. Every permutation of these occurrences
satisfies the same two-sided estimate for either orientation rule.
-/
open Finset ModularGame.Matching Function
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary

variable {I : Type*} [DecidableEq I] {n m : ℕ} [NeZero n] {y : I → Bool}
    {x : I → ZMod n} {L : List I} {e : I}

/-- Explicit no-extra-constant version of the order-of-growth claim. -/
def bounds (n : ℕ) (c : ℝ) :=
  rate*n*Real.log n ≤ 2*c+16400*n ∧ c ≤ 4*(n:ℝ)*Real.log n+n

theorem supply_sum (nd : L.Nodup) (y : I → Bool) (v : Bool) :
    supply y v L = ∑ i ∈ L.toFinset, if v=y i then 0 else 1 := by
  induction L with
  | nil => simp [supply]
  | cons i L ih =>
    rw [supply,ih (List.nodup_cons.mp nd).2,List.toFinset_cons,
      sum_insert (by simpa using (List.nodup_cons.mp nd).1)]

variable [Fintype I]

/-- Any balanced fixed multiset works, independently of the order in
which the single exceptional occurrence is supplied. -/
theorem balanced_bounds (model : Model x y e) (card : Fintype.card I=n)
    (many : ∀ v, n ≤ 2*(∑ i, if v=y i then 0 else 1)+2)
    (len : L.length+1=n) (nd : L.Nodup) (cheap : Bool) (hn : 2 ≤ n) :
    bounds n (eval cheap x L (empty I (ZMod n))) := by
  have one : L.toFinsetᶜ.card = 1 := by
    rw [card_compl,card,List.toFinset_card_of_nodup nd]
    omega
  obtain ⟨j,hj⟩ := card_eq_one.mp one
  refine fixed_bounds model len nd ?_ cheap hn
  intro v
  have b := many v
  rw [← sum_add_sum_compl L.toFinset _,hj,sum_singleton,← supply_sum nd] at b
  split at b <;> omega

theorem shuffled_bounds (model : Model x y e) (card : Fintype.card I=n)
    (many : ∀ v, n ≤ 2*(∑ i, if v=y i then 0 else 1)+2)
    (hn : 2 ≤ n) {c : ℝ} (plan : ShortPlan x (empty I (ZMod n)) c) : bounds n c := by
  rw [plan_shuffle plan (empty_valid _) (by rwa [ZMod.card]),empty_pending,card_univ,card]
  let lo := (rate*n*Real.log n - 16400*n)/2
  let hi := 4*(n:ℝ)*Real.log n + n
  let f (L : List I) := eval true x L (empty I (ZMod n))
  have each (L : List I) (len : L.length=n-1) (nd : L.Nodup) : lo ≤ f L ∧ f L ≤ hi := by
    have h := balanced_bounds model card many (L:=L) (by omega) nd true hn
    unfold lo hi f
    exact ⟨by linarith [h.1],h.2⟩
  have size : n-1 ≤ (univ : Finset I).card := by rw [card_univ,card]; omega
  have lower := shuffle_mono size (f:=fun _ => lo) (g:=f)
    (fun L h nd _ => (each L h nd).1)
  have upper := shuffle_mono size (f:=f) (g:=fun _ => hi)
    (fun L h nd _ => (each L h nd).2)
  rw [shuffle_const size] at lower upper
  exact ⟨by unfold lo f at lower; linarith,upper⟩

namespace Alternating

def bits (m : ℕ) (i : Fin (m+1)) := decide (i.val < m ∧ i.val%2=1)
def input (m : ℕ) (i : Fin (m+1)) : ZMod (m+1) :=
  if i=Fin.last m then -((m/2:ℕ):ZMod (m+1)) else bit (m+1) (bits m i)
def order (m : ℕ) : List (Fin (m+1)) := List.ofFn Fin.castSucc

theorem model (m : ℕ) : Model (input m) (bits m) (Fin.last m) :=
  fun _ ne => ite_eq_right ne

theorem ones (m : ℕ) : (∑ i : Fin m, if i.val%2=1 then 1 else 0 : ℕ) = m/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j%2=1 then (1:ℕ) else 0)]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; split <;> omega

/-- All prefix occurrences, excluding the balancing label. -/
theorem entry (m : ℕ) (i : Fin m) :
    input m i.castSucc = if i.val%2=1 then (1:ZMod (m+1)) else 0 := by
  simp [input,Fin.castSucc_ne_last,bit,bits,i.isLt]

theorem balance (m : ℕ) : input m (Fin.last m) = -((m/2:ℕ):ZMod (m+1)) := by simp [input]

theorem zero (m : ℕ) : ∑ i, input m i = 0 := by
  rw [Fin.sum_univ_castSucc,balance]
  have z := congrArg (fun t : ℕ => (t : ZMod (m+1))) (ones m)
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at z
  simp only [entry,z,add_neg_cancel]

theorem many (m : ℕ) (v : Bool) :
    m+1 ≤ 2*(∑ i, if v=bits m i then 0 else 1)+2 := by
  have t : (∑ i, if (false:Bool)=bits m i then 0 else 1 : ℕ) = m/2 := by
    rw [Fin.sum_univ_castSucc,← ones]
    simp only [bits,Fin.val_castSucc,Fin.val_last,lt_self_iff_false,false_and,decide_false,
      ite_true,add_zero]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val%2=1 <;> simp [h,i.isLt]
  have h : (∑ i, if (false:Bool)=bits m i then 0 else 1 : ℕ) +
      (∑ i, if (true:Bool)=bits m i then 0 else 1 : ℕ) = m+1 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin (m+1), (1:ℕ) := sum_congr rfl (fun i _ => by cases bits m i <;> decide)
      _ = _ := by simp
  cases v <;> omega

theorem initial_order (m : ℕ) : (order m).length=m ∧ (order m).Nodup := by
  rw [order,List.length_ofFn,List.nodup_ofFn]
  exact ⟨rfl,Fin.castSucc_injective _⟩


/-- Both rules on the prescribed alternating prefix. -/
theorem ordered (hm : 1 ≤ m) (cheap : Bool) :
    bounds (m+1) (eval cheap (input m) (order m) (empty _ _)) :=
  balanced_bounds (model m) (Fintype.card_fin _) (many m)
    (by rw [(initial_order m).1]) (initial_order m).2 cheap (by omega)

/-- Any ordered list of m distinct occurrences. The exceptional one
may occur first, last or anywhere in between. -/
theorem any_order (hm : 1 ≤ m) (cheap : Bool) {L : List (Fin (m+1))}
    (len : L.length=m) (nd : L.Nodup) :
    bounds (m+1) (eval cheap (input m) L (empty _ _)) :=
  balanced_bounds (model m) (Fintype.card_fin _) (many m) (by omega) nd cheap (by omega)

/-- An actual uniform pending-index tree with the claimed cost. -/
theorem shorter (hm : 1 ≤ m) :
    ∃ c, ShortPlan (input m) (empty _ _) c ∧ bounds (m+1) c := by
  have card : Fintype.card (Fin (m+1)) = Fintype.card (ZMod (m+1)) := by
    rw [Fintype.card_fin,ZMod.card]
  obtain ⟨c,h⟩ := shortPlan_exists (empty_valid (input m)) card (by simp [empty_pending])
  exact ⟨c,h,shuffled_bounds (model m) (Fintype.card_fin _) (many m) (by omega) h⟩

end Alternating

/-- Uniform ordered-pair upper bound for any all-binary prefix. -/
theorem ordered_upper (card : Fintype.card I = n) (len : L.length+1=n) (nd : L.Nodup)
    (plain : ∀ i ∈ L, x i=0 ∨ x i=1) :
    eval false x L (empty _ _) ≤ 4*(n:ℝ)*Real.log n+n := by
  have one : L.toFinsetᶜ.card = 1 := by
    rw [card_compl,card,List.toFinset_card_of_nodup nd]
    omega
  obtain ⟨e,he⟩ := card_eq_one.mp one
  let y (i : I) := decide (x i=1)
  have model : Model x y e := by
    intro i ne
    have h : i ∈ L := by
      by_contra no
      exact ne (mem_singleton.mp (he ▸ mem_compl.mpr (by simpa using no) : i ∈ ({e} : Finset I)))
    by_cases g : x i=1
    · simp [bit,y,g]
    · simpa only [bit,y,decide_eq_true_eq,ite_eq_right g] using (plain i h).resolve_right g
  exact fixed_upper model len nd false

/-- A direct two-sided n log n inequality once log n exceeds an
absolute threshold. The weaker additive version is valid for all n≥2. -/
theorem bounds.asymptotic {n : ℕ} {c : ℝ} (h : bounds n c)
    (large : 32800/rate ≤ Real.log n) :
    (rate/4)*(n:ℝ)*Real.log n ≤ c ∧ c ≤ 5*(n:ℝ)*Real.log n := by
  obtain ⟨lo,hi⟩ := h
  have e : (32800:ℝ) ≤ Real.log n * rate := (div_le_iff₀ rate_pos).mp large
  have t := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) n)
  have a : 1 ≤ Real.log n := by
    exact le_trans ((one_le_div rate_pos).mpr (by norm_num [rate,beta])) large
  have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) n)
  constructor <;> linarith

end ModularGame.Lower.Binary
