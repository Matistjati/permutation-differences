import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Exact floating coefficients

A family of rational weights on vector columns can be changed to preserve
the weighted sum with at most as many fractional entries as coordinates.
Only the fractional entries are moved, each step freezes at least one.
-/
open Finset
noncomputable section
namespace ModularGame.Blend

abbrev Fractional (q : ℚ) := 0 < q ∧ q < 1

abbrev InBox (q : ℚ) := 0 ≤ q ∧ q ≤ 1

def room (u d : ℚ) := if 0 < d then (1-u)/d else u/(-d)

theorem room_pos {u d : ℚ} (hu : Fractional u) (hd : d ≠ 0) : 0 < room u d := by
  rw [room]
  split
  · exact div_pos (sub_pos.mpr hu.2) (by assumption)
  · rename_i h
    exact div_pos hu.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hd))

theorem stay {u t d : ℚ} (hu : InBox u) (ht : 0 ≤ t)
    (bound : d ≠ 0 → t ≤ room u d) : InBox (u+t*d) := by
  rcases lt_trichotomy d 0 with neg | eq | pos
  · have le := bound neg.ne
    rw [room, ite_eq_right (not_lt.mpr neg.le), le_div_iff₀ (by linarith : 0 < -d)] at le
    constructor <;> nlinarith [hu.2]
  · simpa [eq] using hu
  · have le := bound pos.ne'
    rw [room, ite_eq_left pos, le_div_iff₀ pos] at le
    constructor <;> nlinarith [hu.1]

theorem freeze {u d : ℚ} (hd : d ≠ 0) : ¬ Fractional (u+room u d*d) := by
  rw [room]
  split
  · rw [div_mul_cancel₀ _ hd]
    rintro ⟨h₁,h₂⟩
    linarith
  · have e : u/(-d)*d = -u := by field_simp
    rw [e]
    rintro ⟨h₁,h₂⟩
    linarith

variable {J K : Type*} [DecidableEq J] [Fintype K] {A : Finset J} {u : J → ℚ}

theorem dependent (F : J → K → ℚ) (many : Fintype.card K < A.card) :
    ∃ d : J → ℚ, (∀ j, j ∉ A → d j = 0) ∧ (∑ j ∈ A, d j • F j) = 0 ∧
      ∃ j ∈ A, d j ≠ 0 := by
  have dep : ¬LinearIndependent ℚ (fun j : A => F j) := by
    intro indep
    have := indep.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  let d (a : J) := if h : a ∈ A then g ⟨a,h⟩ else 0
  refine ⟨d, fun a ha => by simp [d,ha], ?_, j, j.property, by simpa [d] using hj⟩
  rw [← sum_attach]
  simpa [d] using hg

theorem compress (A : Finset J) (F : J → K → ℚ) (u : J → ℚ) (box : ∀ j ∈ A, InBox (u j)) :
    ∃ v : J → ℚ, (∀ j ∈ A, InBox (v j)) ∧ (∑ j ∈ A, v j • F j) = ∑ j ∈ A, u j • F j ∧
      (A.filter (fun j => Fractional (v j))).card ≤ Fintype.card K := by
  let S := A.filter (fun j => Fractional (u j))
  by_cases many : Fintype.card K < S.card
  · obtain ⟨d, zero, eq, j, hj, hj'⟩ := dependent F many
    let T := S.filter (fun i => d i ≠ 0)
    obtain ⟨a, ha, min⟩ := exists_min_image T (fun j => room (u j) (d j))
      ⟨j, mem_filter.mpr ⟨hj,hj'⟩⟩
    obtain ⟨as, da⟩ := mem_filter.mp ha
    let t := room (u a) (d a)
    have pt : 0 < t := room_pos (mem_filter.mp as).2 da
    let v (i : J) := u i + t*d i
    have bound (i : J) (hi : i ∈ A) : InBox (v i) := by
      apply stay (box i hi) pt.le
      intro ne
      have hs : i ∈ S := by by_contra hn; exact ne (zero i hn)
      exact min i (mem_filter.mpr ⟨hs,ne⟩)
    have shrink : (A.filter (fun i => Fractional (v i))).card < S.card := by
      apply card_lt_card
      constructor
      · intro i hi
        by_contra hn
        obtain ⟨ia, iv⟩ := mem_filter.mp hi
        exact hn (mem_filter.mpr ⟨ia, by simpa [v,zero i hn] using iv⟩)
      · intro sub
        exact freeze da (mem_filter.mp (sub as)).2
    have same : (∑ i ∈ A, v i • F i) = ∑ i ∈ A, u i • F i := by
      have linear : (∑ i ∈ A, d i • F i) = 0 := by
        rw [← eq]
        symm
        exact sum_subset (filter_subset _ _) (fun i _ hn => by rw [zero i hn, zero_smul])
      simp only [v, add_smul, mul_smul, sum_add_distrib, ← smul_sum, linear, smul_zero, add_zero]
    obtain ⟨w, hw, same', few⟩ := compress A F v bound
    exact ⟨w, hw, same'.trans same, few⟩
  · exact ⟨u, box, rfl, le_of_not_gt many⟩
termination_by (A.filter (fun j => Fractional (u j))).card
decreasing_by exact shrink

end ModularGame.Blend
