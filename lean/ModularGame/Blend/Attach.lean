import ModularGame.Blend.Tree
import ModularGame.Levels
import ModularGame.DenseSums

/-!
# Attaching occurrences to the retained edges

Within each value, pair the j-th input occurrence with the j-th source
of that displacement in the blended permutation, up to the smaller count.
-/
open Finset
noncomputable section
namespace ModularGame.Blend
open Levels
variable {I G : Type*} [DecidableEq G] [Fintype I] [Fintype G]
  {A : Finset I} {x : I → G} {y : G → G}

def byValue (A : Finset I) (x : I → G) (v : G) := A.filter (fun i => x i = v)

def occurrence (A : Finset I) (x : I → G) (i : I) :=
  position (byValue A x (x i)) (Fintype.equivFin I) i

def keep (A : Finset I) (x : I → G) (y : G → G) :=
  A.filter (fun i => occurrence A x i < freq univ y (x i))

theorem keep_count (A : Finset I) (x : I → G) (y : G → G) (v : G) :
    freq (keep A x y) x v = min (freq A x v) (freq univ y v) := by
  have eq : (keep A x y).filter (fun i => x i = v) =
      initial (byValue A x v) (Fintype.equivFin I) (freq univ y v) := by
    ext i
    unfold keep initial byValue
    rw [mem_filter, mem_filter, mem_filter, mem_filter]
    by_cases h : x i = v <;> simp [occurrence,byValue,h]
  rw [freq, eq, initial_card _ (Fintype.equivFin I).injective, min_comm]
  rfl

theorem pair_colors (A : Finset I) (x : I → G) (y : G → G) :
    ∃ src : I → G, Set.InjOn src ↑(keep A x y) ∧ ∀ i ∈ keep A x y, y (src i) = x i := by
  have pick : ∀ i, ∃ s, i ∈ keep A x y →
      y s = x i ∧ occurrence univ y s = occurrence A x i := by
    intro i
    by_cases h : i ∈ keep A x y
    · have lt := (mem_filter.mp h).2
      have eq := position_range (byValue univ y (x i)) (Fintype.equivFin G).injective
      have mem : occurrence A x i ∈ range (byValue univ y (x i)).card := mem_range.mpr lt
      rw [← eq] at mem
      obtain ⟨s, hs, rank⟩ := mem_image.mp mem
      have same := (mem_filter.mp hs).2
      exact ⟨s, fun _ => ⟨same, by rw [occurrence, same]; exact rank⟩⟩
    · exact ⟨x i, fun hi => (h hi).elim⟩
  choose src chosen using pick
  refine ⟨src, ?_, fun i hi => (chosen i hi).1⟩
  intro i hi j hj eq
  have cl : x i = x j := (chosen i hi).1.symm.trans ((congrArg y eq).trans (chosen j hj).1)
  have he : occurrence A x i = occurrence A x j :=
    (chosen i hi).2.symm.trans ((congrArg (occurrence univ y) eq).trans (chosen j hj).2)
  unfold occurrence at he
  rw [cl] at he
  exact position_inj (byValue A x (x j)) (Fintype.equivFin I).injective
    (mem_filter.mpr ⟨(mem_filter.mp hi).1, cl⟩) (mem_filter.mpr ⟨(mem_filter.mp hj).1,rfl⟩) he

variable [AddCommGroup G] {σ : Equiv.Perm G} {e : G → ℚ}

theorem attach (A : Finset I) (x : I → G) (σ : Equiv.Perm G) :
    ∃ M : Matching I G, M.Valid x ∧ M.used = keep A x (color σ) ∧
      ∀ i ∈ M.used, M.dest x i = σ (M.src i) := by
  obtain ⟨src, inj, eq⟩ := pair_colors A x (color σ)
  let M : Matching I G := ⟨keep A x (color σ),src⟩
  have he (i : I) (hi : i ∈ M.used) : M.dest x i = σ (M.src i) := by
    change src i + x i = σ (src i)
    rw [← eq i hi, color]
    abel
  refine ⟨M, ⟨inj, ?_⟩, rfl, he⟩
  intro i hi j hj same
  rw [he i hi, he j hj] at same
  exact inj hi hj (σ.injective same)

theorem Deficit.error (err : Deficit (freq A x) (A.image x) σ e)
    (card : Fintype.card I = Fintype.card G) (a : G) :
    (freq A x a : ℚ) ≤ freq (keep A x (color σ)) x a + e a := by
  rw [keep_count]
  rcases le_total (freq A x a) (freq univ (color σ) a) with small | large
  · rw [min_eq_left small]
    exact le_add_of_nonneg_right (err.1 a)
  rw [min_eq_right large]
  by_cases mem : a ∈ A.image x
  · have total : mass (freq A x) (A.image x) = (A.card : ℚ) := by
      unfold mass
      rw [← Nat.cast_sum, freq_support]
    have h := err.2.2 a mem
    rw [total] at h
    have le : (A.card : ℚ) ≤ (Fintype.card G : ℚ) :=
      Nat.cast_le.mpr ((card_le_univ A).trans card.le)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card G : ℚ))
    exact h.trans (mul_le_mul_of_nonneg_right le
      (add_nonneg (Nat.cast_nonneg _) (err.1 a)))
  · have zero := Nat.eq_zero_of_not_pos (mt freq_pos.mp mem)
    rw [zero, Nat.cast_zero]
    exact add_nonneg (Nat.cast_nonneg _) (err.1 a)

theorem Deficit.missed [DecidableEq I] (err : Deficit (freq A x) (A.image x) σ e)
    (card : Fintype.card I = Fintype.card G) :
    (A \ keep A x (color σ)).card ≤ 30*(A.image x).card * depth (Fintype.card G) := by
  have h := sum_le_sum (s := univ) (fun a _ => err.error card a)
  rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, freq_sum, freq_sum] at h
  have upper := h.trans (add_le_add_right err.2.1 _)
  have nat : A.card ≤ (keep A x (color σ)).card +
      30*(A.image x).card * depth (Fintype.card G) := by exact_mod_cast upper
  rw [card_sdiff_of_subset (show keep A x (color σ) ⊆ A from filter_subset _ _)]
  omega

end ModularGame.Blend
