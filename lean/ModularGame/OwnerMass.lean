import ModularGame.Collect
import ModularGame.SmoothCross
import ModularGame.RobustMixture

/-!
# Normalized owner-plus-label distributions

Each row is a subprobability, assigning no mass to a free record.
Past rows keep their original mass even if their owner later changes.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth
open Many

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {X Y U : Finset G} {R : G → Option G} {S : State I G} {x : I → G}
  {m k Δ d : ℕ} {a : ℝ} {p : G × G}

def weight (X Y : Finset G) := (X.card:ℝ)*Y.card

def normalize (X Y : Finset G) (f : G → ℕ) (g : G) := (f g:ℝ) / weight X Y

def initial (X Y : Finset G) (R : G → Option G) := normalize X Y (row X Y R)

def histogram (S : State I G) (X Y : Finset G) := normalize X Y (S.counts X Y)

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
theorem weight_pos (xp : 0 < X.card) (yp : 0 < Y.card) : 0 < weight X Y := by
  unfold weight
  positivity

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
theorem normalize_nn (X Y : Finset G) (f : G → ℕ) (g : G) :
    0 ≤ normalize X Y f g := by
  unfold normalize weight
  positivity

theorem initial_subprob (xp : 0 < X.card) (yp : 0 < Y.card) (R : G → Option G) :
    Subprob (initial X Y R) := by
  refine ⟨normalize_nn _ _ _,?_⟩
  unfold initial normalize
  rw [← sum_div,div_le_iff₀ (weight_pos xp yp),one_mul,← Nat.cast_sum,weight]
  exact_mod_cast row_mass X Y R

def Scale (X Y : Finset G) (Δ d : ℕ) (a : ℝ) :=
  d * ((X.card:ℝ) * (Y.card+X.card*(Δ:ℝ))) ≤ a * (weight X Y)^2

theorem initial_energy (xp : 0 < X.card) (yp : 0 < Y.card) (sep : Separate R)
    (sparse : Sparse Y Δ) (fit : Scale X Y Δ d a) :
    d * quad (initial X Y R) ≤ a := by
  rw [quad_sum]
  simp only [initial,normalize,div_pow,← sum_div,← Nat.cast_pow,← Nat.cast_sum]
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos (weight_pos xp yp) _)]
  refine le_trans ?_ fit
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast row_energy sep sparse X) (Nat.cast_nonneg _)

theorem histogram_mass (xp : 0 < X.card) (yp : 0 < Y.card) (le : S.held.card ≤ k) :
    ∑ i, histogram S X Y i ≤ (k:ℝ) := by
  unfold histogram normalize
  rw [← sum_div,div_le_iff₀ (weight_pos xp yp),← Nat.cast_sum,weight]
  exact_mod_cast (S.counts_mass X Y).trans (Nat.mul_le_mul_right _ le)

theorem histogram_next (h : S.Ready x U m) (hp : p ∈ S.pool U) (X Y : Finset G) :
    histogram (S.next x p) X Y = histogram S X Y + initial X Y (S.read x p) := by
  funext i
  simp only [histogram,h.counts_add hp,initial,normalize,Pi.add_apply,Nat.cast_add,add_div]

theorem initial_mean (h : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m)
    (xp : 0 < X.card) (yp : 0 < Y.card) (i : G) :
    ∑ p ∈ S.pool U, initial X Y (S.read x p) i ≤ (S.pool U).card * (4/(Fintype.card G:ℝ)) := by
  have nn : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have bound : ∑ p ∈ S.pool U, row X Y (S.read x p) i ≤ X.card*Y.card*(4*(S.ends U).card) := by
    refine (row_draw h.ok (pair_ok h.ok) (P:=S.ends U) sdiff_subset X Y i).trans ?_
    exact Nat.mul_le_mul_left _ (by have := h.half room; omega)
  unfold initial normalize
  rw [← sum_div,← Nat.cast_sum,div_le_iff₀ (weight_pos xp yp)]
  apply le_trans (b:=(X.card:ℝ)*Y.card*(4*(S.ends U).card))
  · exact_mod_cast bound
  rw [State.pool,choice_count,Nat.cast_mul,weight]
  apply le_of_eq
  field_simp

end ModularGame.Smooth
