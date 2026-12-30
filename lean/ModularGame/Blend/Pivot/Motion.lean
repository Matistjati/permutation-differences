import ModularGame.Blend.Float
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# One bounded movement in the compression tableau

Artificial columns have height zero. They can block the entering
column immediately. A zero blocking time is legal whenever the
corresponding direction is nonzero.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot

variable {I J : Type*}

def gap (h u d : ℚ) := if 0 < d then (h-u)/d else u/(-d)

theorem gap_ok {h u d : ℚ} (box : 0 ≤ u ∧ u ≤ h) (nz : d ≠ 0) :
    0 ≤ gap h u d ∧ (u + gap h u d*d = 0 ∨ u + gap h u d*d = h) := by
  unfold gap
  split
  · rename_i pos
    exact ⟨div_nonneg (sub_nonneg.mpr box.2) pos.le,
      Or.inr (by rw [div_mul_cancel₀ _ nz]; ring)⟩
  rename_i nonpos
  have neg := lt_of_le_of_ne (le_of_not_gt nonpos) nz
  exact ⟨div_nonneg box.1 (neg_pos.mpr neg).le,
    Or.inl (by field_simp; ring)⟩

theorem gap_move {h u d t : ℚ} (box : 0 ≤ u ∧ u ≤ h) (ht : 0 ≤ t)
    (bound : d ≠ 0 → t ≤ gap h u d) : 0 ≤ u+t*d ∧ u+t*d ≤ h := by
  rcases lt_trichotomy d 0 with neg|eq|pos
  · have le := bound neg.ne
    rw [gap, ite_eq_right (not_lt.mpr neg.le),le_div_iff₀ (neg_pos.mpr neg)] at le
    constructor <;> nlinarith [box.2]
  · simpa only [eq,mul_zero,add_zero] using box
  have le := bound pos.ne'
  rw [gap,ite_eq_left pos,le_div_iff₀ pos] at le
  constructor <;> nlinarith [box.1]

def Meets (h x d : I → ℚ) (u t : ℚ) :=
  0 ≤ t ∧ InBox (u+t) ∧ (∀ i, 0 ≤ x i+t*d i ∧ x i+t*d i ≤ h i) ∧
  (u+t = 1 ∨ ∃ i, d i ≠ 0 ∧ (x i+t*d i = 0 ∨ x i+t*d i = h i))

theorem first [Fintype I] (h x d : I → ℚ) (u : ℚ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ h i) (enter : InBox u) : ∃ t, Meets h x d u t := by
  by_cases all : ∀ i, d i ≠ 0 → 1-u ≤ gap (h i) (x i) (d i)
  · have nn := sub_nonneg.mpr enter.2
    exact ⟨1-u,nn,by rw [show u+(1-u)=1 by ring]; exact ⟨zero_le_one,le_rfl⟩,
      fun i => gap_move (box i) nn (all i),Or.inl (by ring)⟩
  push Not at all
  obtain ⟨j,nonzero,lt⟩ := all
  let S := univ.filter (fun i => d i ≠ 0)
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,nonzero⟩
  obtain ⟨k,hk,small⟩ := exists_min_image S (fun i => gap (h i) (x i) (d i)) ⟨j,hj⟩
  have nz := (mem_filter.mp hk).2
  obtain ⟨nn,frozen⟩ := gap_ok (box k) nz
  have le := (small j hj).trans lt.le
  refine ⟨_,nn,⟨add_nonneg enter.1 nn,by linarith only [le]⟩,
    fun i => gap_move (box i) nn (fun nz' => small i (mem_filter.mpr ⟨mem_univ _,nz'⟩)),
    Or.inr ⟨k,nz,frozen⟩⟩

variable [DecidableEq J] {b : I → J} {e : J} {d : I → ℚ} {x : J → ℚ} {t : ℚ}

def change (b : I → J) (e : J) (x : J → ℚ) (d : I → ℚ) (t : ℚ) (j : J) :=
  x j + t * ((if j = e then 1 else 0) + Function.extend b d 0 j)

theorem input (fresh : e ∉ Set.range b) : change b e x d t e = x e+t := by
  rw [change,Function.extend_apply' _ _ _ fresh]
  simp

theorem basic (inj : Function.Injective b) (fresh : e ∉ Set.range b) (i : I) :
    change b e x d t (b i) = x (b i)+t*d i := by
  have ne : b i ≠ e := fun eq => fresh ⟨i,eq⟩
  rw [change,ite_eq_right ne,inj.extend_apply,zero_add]

theorem fixed {j : J} (other : j ≠ e) (out : j ∉ Set.range b) :
    change b e x d t j = x j := by
  rw [change,ite_eq_right other,Function.extend_apply' _ _ _ out]
  simp

end ModularGame.Blend.Pivot
