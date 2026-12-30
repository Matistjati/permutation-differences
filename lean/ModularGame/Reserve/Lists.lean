import ModularGame.Reserve.Tour
import ModularGame.Energy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Disjoint occurrence indices with distinct partial sums

We work with an arbitrary map to a finite abelian group, e.g.
reduction modulo K after subtracting the base displacement.
No assumption of independent sampling is used for these lists.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve

variable {H I : Type*} [AddCommGroup H] {r : I → H} {U : Finset I}
  {l : ℕ → I} {k i : ℕ} {u : I}

def pos (r : I → H) (l : ℕ → I) (i : ℕ) := ∑ t ∈ range i, r (l t)

@[simp] theorem pos_zero (r : I → H) (l : ℕ → I) : pos r l 0 = 0 := by simp [pos]

theorem pos_next (r : I → H) (l : ℕ → I) (i : ℕ) :
    pos r l (i+1) = pos r l i + r (l i) := sum_range_succ _ _

structure ListOK (r : I → H) (U : Finset I) (k : ℕ) (l : ℕ → I) : Prop where
  mem : ∀ i < k, l i ∈ U
  noReuse : ∀ i < k, ∀ j < k, l i = l j → i = j
  distinct : ∀ i ≤ k, ∀ j ≤ k, pos r l i = pos r l j → i = j

theorem ListOK.start (r : I → H) (U : Finset I) (l : ℕ → I) : ListOK r U 0 l :=
  ⟨by omega,by omega,by omega⟩

theorem pos_keep (le : i ≤ k) (r : I → H) (l : ℕ → I) (u : I) :
    pos r (Function.update l k u) i = pos r l i := by
  apply sum_congr rfl
  intro t ht
  have ne := ne_of_lt (lt_of_lt_of_le (mem_range.mp ht) le)
  rw [Function.update_of_ne ne]

theorem pos_end (r : I → H) (l : ℕ → I) (k : ℕ) (u : I) :
    pos r (Function.update l k u) (k+1) = pos r l k + r u := by
  rw [pos_next,pos_keep le_rfl,Function.update_self]

theorem ListOK.append (s : ListOK r U k l) (hu : u ∈ U)
    (fresh : ∀ i < k, l i ≠ u) (next : ∀ i ≤ k, pos r l i ≠ pos r l k + r u) :
    ListOK r U (k+1) (Function.update l k u) := by
  constructor
  · intro j hj
    by_cases h : j = k
    · simpa [h] using hu
    · rw [Function.update_of_ne h]
      exact s.mem j (by omega)
  · intro i hi j hj eq
    by_cases h : i = k
    · subst i
      by_cases e : j = k
      · exact e.symm
      rw [Function.update_self,Function.update_of_ne e] at eq
      exact (fresh j (by omega) eq.symm).elim
    by_cases e : j = k
    · subst j
      rw [Function.update_of_ne h,Function.update_self] at eq
      exact (fresh i (by omega) eq).elim
    rw [Function.update_of_ne h,Function.update_of_ne e] at eq
    exact s.noReuse _ (by omega) _ (by omega) eq
  · intro i hi j hj eq
    by_cases h : i ≤ k
    · rw [pos_keep h] at eq
      by_cases e : j ≤ k
      · rw [pos_keep e] at eq
        exact s.distinct _ h _ e eq
      rw [show j = k+1 by omega,pos_end] at eq
      exact (next _ h eq).elim
    by_cases e : j ≤ k
    · rw [show i = k+1 by omega,pos_end,pos_keep e] at eq
      exact (next _ e eq.symm).elim
    omega

variable [DecidableEq H] [Nonempty I]

theorem outside {α : Type*} {A B : Finset α} (more : B.card < A.card) :
    ∃ a ∈ A, a ∉ B := by
  by_contra! h
  exact Nat.not_le.mpr more (card_le_card h)

theorem greedy_list (many : 2*k ≤ (U.image r).card) :
    ∃ l, ListOK r U k l := by
  induction k with
  | zero => exact ⟨fun _ => Classical.arbitrary I,.start _ _ _⟩
  | succ k ih =>
    obtain ⟨l,s⟩ := ih (by omega)
    let A := (range k).image (fun j => r (l j))
    let B := (range (k+1)).image (fun j => pos r l j - pos r l k)
    have ca : A.card ≤ k := card_image_le.trans_eq (card_range _)
    have cb : B.card ≤ k+1 := card_image_le.trans_eq (card_range _)
    obtain ⟨a,ha,miss⟩ := outside (show (A ∪ B).card < (U.image r).card from
      (card_union_le _ _).trans_lt (by omega))
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    refine ⟨_,s.append hu ?_ ?_⟩
    · intro j hj eq
      exact miss (mem_union_left _ (mem_image.mpr
        ⟨j,mem_range.mpr hj,congrArg r eq⟩))
    · intro j hj eq
      exact miss (mem_union_right _ (mem_image.mpr
        ⟨j,mem_range.mpr (by omega),by rw [eq]; abel⟩))

variable [DecidableEq I] {D : Finset H} {K : AddSubgroup H} {p : ℕ → H}

omit [DecidableEq H] [Nonempty I] in
theorem ListOK.size (s : ListOK r U k l) : ((range k).image l).card = k := by
  exact (card_image_iff.mpr (fun _ hi _ hj =>
    s.noReuse _ (mem_range.mp hi) _ (mem_range.mp hj))).trans (card_range _)

omit [DecidableEq H] [Nonempty I] in
theorem ListOK.subset (s : ListOK r U k l) : (range k).image l ⊆ U := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact s.mem i (mem_range.mp hi)

theorem Tour.list (path : Tour D K p) (large : k < Nat.card K)
    (many : ∀ a ∈ D, k ≤ freq U r a) :
    ∃ l, ListOK r U k l ∧ ∀ i ≤ k, pos r l i = p i := by
  induction k with
  | zero =>
    exact ⟨fun _ => Classical.arbitrary I,.start _ _ _,by simp [path.start]⟩
  | succ k ih =>
    obtain ⟨l,s,eq⟩ := ih (by omega) (fun a ha => (Nat.le_succ k).trans (many a ha))
    have cnt := many _ (path.step k large)
    obtain ⟨u,hu,free⟩ := outside (s.size.trans_lt cnt)
    obtain ⟨mem,step⟩ := mem_filter.mp hu
    have last : pos r l k + r u = p (k+1) := by rw [eq _ le_rfl,step]; abel
    refine ⟨Function.update l k u,s.append mem ?_ ?_,?_⟩
    · intro i hi same
      exact free (mem_image.mpr ⟨i,mem_range.mpr hi,same⟩)
    · intro i hi e
      rw [last,eq _ hi] at e
      have := path.simple _ (by omega) _ large e
      omega
    · intro i hi
      by_cases h : i ≤ k
      · rw [pos_keep h,eq _ h]
      rw [show i = k+1 by omega,pos_end,last]

def common (U : Finset I) (r : I → H) (k : ℕ) :=
  (U.image r).filter (fun a => k ≤ freq U r a)

omit [AddCommGroup H] [Nonempty I] [DecidableEq I] in
theorem rare_count {V : Finset I} {m : ℕ} (size : (V.image r).card ≤ m)
    (incl : U ⊆ V) (k : ℕ) :
    (U.filter (fun i => r i ∉ common U r k)).card ≤ m*k := by
  let R := U.image r \ common U r k
  have cap : R.card ≤ m := (card_le_card
    (sdiff_subset.trans (image_mono r incl))).trans size
  have cost (a : H) (ha : a ∈ R) : freq U r a ≤ k := by
    obtain ⟨hit,miss⟩ := mem_sdiff.mp ha
    exact (lt_of_not_ge (fun h => miss (mem_filter.mpr ⟨hit,h⟩))).le
  have total := sum_le_sum cost
  unfold freq at total
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul] at total
  refine (card_le_card ?_).trans (total.trans (Nat.mul_le_mul_right _ cap))
  intro i hi
  obtain ⟨mem,bad⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,mem_sdiff.mpr ⟨mem_image_of_mem _ mem,bad⟩⟩

omit [DecidableEq I] in
theorem lists_or_concentrated [Finite H] (r : I → H) (U : Finset I) (k : ℕ) :
    (∃ l, ListOK r U k l) ∨ ∃ K : AddSubgroup H, Nat.card K ≤ k ∧
      ∃ V ⊆ U, U.card ≤ V.card + 2*k*k ∧ ∀ i ∈ V, r i ∈ K := by
  classical
  by_cases large : 2*k ≤ (U.image r).card
  · exact Or.inl (greedy_list large)
  let D := common U r k
  obtain ⟨K,p,sub,t⟩ := directed_tour D
  by_cases big : k < Nat.card K
  · obtain ⟨l,ok,_⟩ := t.list big (fun _ ha => (mem_filter.mp ha).2)
    exact Or.inl ⟨l,ok⟩
  let V := U.filter (fun i => r i ∈ D)
  refine Or.inr ⟨K,le_of_not_gt big,V,filter_subset _ _,?_,
    fun i hi => sub _ (mem_filter.mp hi).2⟩
  have total := card_filter_add_card_filter_not (s := U) (fun i => r i ∈ D)
  have tail := rare_count (le_of_not_ge large) (Subset.refl U) k
  exact total.symm.le.trans (Nat.add_le_add_left tail _)

end ModularGame.Reserve
