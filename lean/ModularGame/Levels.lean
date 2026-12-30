import ModularGame.Sparse
import Mathlib.Data.Prod.Lex

/-!
# Ordering occurrence indices by level

The rank of an index within one value is zero-based. Sorting by this
rank, with the original enumeration as a tiebreaker, defines all prefix
sets at once.
-/
open Finset
noncomputable section
namespace ModularGame.Levels

variable {I K : Type*} [LinearOrder K] {S : Finset I} {f : I → K} {i j : I}

def position (S : Finset I) (f : I → K) (i : I) := (S.filter (fun j => f j < f i)).card

def initial (S : Finset I) (f : I → K) (n : ℕ) :=
  S.filter (fun i => position S f i < n)

theorem position_strict (hi : i ∈ S) (lt : f i < f j) : position S f i < position S f j := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨h, e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h, e.trans lt⟩
  · intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi, lt⟩))).2

theorem position_lt (hi : i ∈ S) (f : I → K) : position S f i < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun sub => lt_irrefl _ (mem_filter.mp (sub hi)).2⟩

theorem position_inj (S : Finset I) (inj : Function.Injective f) :
    Set.InjOn (position S f) ↑S := by
  intro i hi j hj eq
  rcases lt_trichotomy (f i) (f j) with lt | e | gt
  · exact ((position_strict hi lt).ne eq).elim
  · exact inj e
  · exact ((position_strict hj gt).ne eq.symm).elim

theorem position_range (S : Finset I) (inj : Function.Injective f) :
    S.image (position S f) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (position_lt hi f)
  · rw [card_range, card_image_iff.mpr (position_inj S inj)]

theorem initial_card (S : Finset I) (inj : Function.Injective f) (n : ℕ) :
    (initial S f n).card = min n S.card := by
  have sub : initial S f n ⊆ S := filter_subset _ _
  have smaller : Set.InjOn (position S f) ↑(initial S f n) :=
    fun _ hi _ hj => position_inj S inj (sub hi) (sub hj)
  have he : (initial S f n).image (position S f) = range (min n S.card) := by
    rw [initial, ← filter_image (p := fun u => u < n), position_range S inj]
    ext j
    simp [lt_min_iff, and_comm]
  rw [← card_image_iff.mpr smaller, he, card_range]

variable {G : Type*} [Fintype I] [DecidableEq G] {x : I → G} {m c d : ℕ}

/-- The arbitrary but fixed enumeration serves as a tiebreaker. -/
def label (x : I → G) (z : G) := univ.filter (fun i => x i = z)

def level (x : I → G) (i : I) := position (label x (x i)) (Fintype.equivFin I) i

def layer (x : I → G) (c : ℕ) := univ.filter (fun i => level x i < c)

def orderKey (x : I → G) (i : I) := toLex (level x i, Fintype.equivFin I i)

def pref (x : I → G) (m : ℕ) := initial univ (orderKey x) m

theorem level_lt (x : I → G) (i : I) : level x i < freq univ x (x i) :=
  position_lt (S := label x (x i)) (i := i) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    (Fintype.equivFin I)

theorem order_injective (x : I → G) : Function.Injective (orderKey x) := by
  intro i j e
  exact (Fintype.equivFin I).injective (congrArg Prod.snd (toLex.injective e))

theorem pref_card (x : I → G) (m : ℕ) :
    (pref x m).card = min m (Fintype.card I) := by
  rw [pref, initial_card _ (order_injective x), card_univ]

theorem pref_mono (x : I → G) : Monotone (pref x) := by
  intro a b le i hi
  obtain ⟨hu, lt⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hu, lt.trans_le le⟩

theorem layer_mono (x : I → G) : Monotone (layer x) := by
  intro a b le i hi
  obtain ⟨hu, lt⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hu, lt.trans_le le⟩

theorem layer_freq (x : I → G) (c : ℕ) (z : G) :
    freq (layer x c) x z = min c (freq univ x z) := by
  have eq : (layer x c).filter (fun i => x i = z) =
      initial (label x z) (Fintype.equivFin I) c := by
    ext i
    unfold layer initial label
    rw [mem_filter, mem_filter, mem_filter, mem_filter]
    by_cases h : x i = z <;> simp [label, level, h]
  rw [freq, eq, initial_card _ (Fintype.equivFin I).injective]
  rfl

theorem pref_sub (le : m ≤ (layer x c).card) : pref x m ⊆ layer x c := by
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  by_contra! h
  have sub : layer x c ⊆ univ.filter (fun j => orderKey x j < orderKey x i) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, Prod.Lex.toLex_lt_toLex.mpr
      (.inl ((mem_filter.mp hj).2.trans_le h))⟩
  exact (not_lt_of_ge (le.trans (card_le_card sub))) (mem_filter.mp hi).2

variable [Fintype G]

theorem layer_formula (x : I → G) (c : ℕ) :
    (layer x c).card = ∑ z, min c (freq univ x z) := by
  rw [← freq_sum (layer x c) x]
  simp only [layer_freq]

/-- Discrete concavity in the form needed for the cutoff. -/
theorem layer_ratio (x : I → G) (le : c ≤ d) :
    c * (layer x d).card ≤ d * (layer x c).card := by
  rw [layer_formula, layer_formula, mul_sum, mul_sum]
  apply sum_le_sum
  intro z _
  by_cases hc : c ≤ freq univ x z
  · rw [min_eq_left hc, mul_comm d]
    exact Nat.mul_le_mul_left _ (min_le_left _ _)
  · rw [min_eq_right (by omega : freq univ x z ≤ c),
      min_eq_right (by omega : freq univ x z ≤ d)]
    exact Nat.mul_le_mul_right _ le


variable {L : ℕ}

omit [Fintype G] in
theorem cutoff (x : I → G) (L : ℕ) :
    ∃ c ≤ L, L*c ≤ (layer x c).card ∧
      (c < L → (layer x (c+1)).card < L*(c+1)) := by
  let S := (range (L+1)).filter (fun c => L*c ≤ (layer x c).card)
  have nonempty : S.Nonempty := ⟨0, by simp [S]⟩
  let c := S.max' nonempty
  have hc : c ∈ S := S.max'_mem nonempty
  obtain ⟨hc', enough⟩ := mem_filter.mp hc
  refine ⟨c, Nat.le_of_lt_succ (mem_range.mp hc'), enough, ?_⟩
  intro small
  by_contra! h
  have hn : c+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
  have : c+1 ≤ c := le_max' S _ hn
  omega

theorem lower_layers (bound : L*c ≤ (layer x c).card) (le : d ≤ c) :
    L*d ≤ (layer x d).card := by
  by_cases pc : c = 0
  · rw [show d = 0 by omega, mul_zero]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero pc)
  calc
    _ = d*(L*c) := by ring
    _ ≤ d*(layer x c).card := Nat.mul_le_mul_left _ bound
    _ ≤ _ := layer_ratio x le

theorem prefix_cap (pl : 0 < L) (bound : L*c ≤ (layer x c).card)
    (small : m ≤ (layer x c).card) (z : G) : freq (pref x m) x z ≤ quota m L := by
  by_cases zero : m = 0
  · have h := pref_card x m
    rw [zero, min_eq_left (Nat.zero_le _)] at h
    rw [zero, card_eq_zero.mp h]
    simp [freq]
  let d := quota m L
  by_cases le : d ≤ c
  · have md : m ≤ L*d := by
      rw [mul_comm]
      exact (quota_range (Nat.pos_of_ne_zero zero) pl).1
    have low := pref_sub (md.trans (lower_layers bound le))
    exact (freq_mono low x z).trans ((layer_freq x d z).le.trans (min_le_left _ _))
  · exact (freq_mono (pref_sub small) x z).trans
      ((layer_freq x c z).le.trans ((min_le_left _ _).trans (le_of_not_ge le)))

omit [Fintype G] in
theorem pref_eq_layer (x : I → G) (c : ℕ) :
    pref x (layer x c).card = layer x c := by
  exact eq_of_subset_of_card_le (pref_sub le_rfl) (by
    rw [pref_card, min_eq_left (card_le_univ _)])

variable [DecidableEq I]

theorem outside_few (fail : (layer x (c+1)).card < L*(c+1)) :
    ((layer x c)ᶜ.image x).card < L := by
  let A := (layer x c)ᶜ.image x
  have large (z : G) (hz : z ∈ A) : c+1 ≤ freq univ x z := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have ge : c ≤ level x i :=
      le_of_not_gt (fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact ge.trans_lt (level_lt x i)
  apply Nat.lt_of_mul_lt_mul_right (a := c+1)
  calc
    _ = ∑ z ∈ A, min (c+1) (freq univ x z) :=
      (sum_const_nat fun z hz => min_eq_left (large z hz)).symm
    _ ≤ ∑ z, min (c+1) (freq univ x z) := sum_le_sum_of_subset (subset_univ _)
    _ = (layer x (c+1)).card := (layer_formula _ _).symm
    _ < _ := fail

/-- Either a full square of indices can be reserved, or fewer than L
distinct values occur in the complement. Every reserved prefix respects
the multiplicity cap. -/
theorem reserve (x : I → G) (pl : 0 < L) :
    ∃ t, Reserved x L t (pref x) ∧ (t = L^2 ∨ ((pref x t)ᶜ.image x).card < L) := by
  obtain ⟨c, cl, good, fail⟩ := cutoff x L
  let t := min (layer x c).card (L^2)
  have le : t ≤ (layer x c).card := min_le_left _ _
  have small : t ≤ L^2 := min_le_right _ _
  refine ⟨t, ⟨small, fun _ _ h _ => pref_mono x h, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [pref_card, min_eq_left (hj.trans (le.trans (card_le_univ _)))]
  · intro j hj z
    exact prefix_cap pl good (hj.trans le) z
  · by_cases eq : c = L
    · subst c
      left
      exact min_eq_right (by rw [sq]; exact good)
    · specialize fail (by omega)
      have cap : (layer x c).card ≤ L^2 :=
        (card_le_card (layer_mono x (Nat.le_succ c))).trans (fail.le.trans
          (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)))
      right
      rw [show t = (layer x c).card from min_eq_left cap, pref_eq_layer]
      exact outside_few fail

end ModularGame.Levels
