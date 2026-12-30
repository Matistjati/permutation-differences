import ModularGame.DualPreparation
import ModularGame.WalkBatch
import ModularGame.Exponents
import ModularGame.ProgressTail

/-!
# Joint preparation and sampling

For w at least sixteen and n less than 2^w, use 16mw random path
reversals on m holes. After preparation the completing permutation
may be chosen arbitrarily as a function of the resulting matching.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Matching Mixing Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {X : Finset I} {w j Q d r C n : ℕ}

theorem spectral_error (big : n < 2^w) (lo : 16 ≤ w) :
    8*(n:ℝ)*Few.decay w ≤ 1/8 := by
  have decay : 0 ≤ Few.decay w := (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Few.log_envelope big)
    (show (0:ℝ) ≤ 8 by norm_num)) decay).trans
  rw [mul_assoc,Few.envelope,Few.decay,← Real.exp_add,
    show (w:ℝ) + -16*w = -(15*w) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  have wl : (16:ℝ) ≤ w := by exact_mod_cast lo
  linarith only [wl,Real.add_one_le_exp (15*w)]

theorem preparation (ok : M.Valid x) (mp : 0 < M.holes.card)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) :
    forecast x (fun N => flag (¬ Prepared N x (Few.spectral M.holes.card w)))
      (Few.steps M.holes.card w) M ≤ 1/8 := by
  have cap := Few.spectral_cap mp (show 0 < w by omega)
    ((card_le_univ M.holes).trans_lt big)
  have both := both_sides ok mp (Few.margin_nn _ _) cap
  exact both.trans ((mul_le_mul_of_nonneg_left (Few.spectral_decay mp w) (by positivity)).trans
    (spectral_error big lo))

variable [DecidableEq I] [Fintype I] [Nonempty I] [Nonempty ↥X]
  {D : Finset (AddChar G ℂ)}

def failure (x : I → G) (X : Finset I) (Q j C d r : ℕ)
    (complete : Matching I G → Equiv.Perm G) (N : Matching I G) :=
  avg (fun h => avg (fun z => flag (¬ Productive N x X Q j C d r (complete N) h z)))

omit [Nonempty I] [Fintype I] in
theorem failure_le_one (x : I → G) (X : Finset I) [Nonempty ↥X] (Q j C d r : ℕ)
    (complete : Matching I G → Equiv.Perm G) (N : Matching I G) :
    failure x X Q j C d r complete N ≤ 1 := by
  apply le_trans _ (constant (α:=G) (1:ℝ)).le
  apply mono
  intro h
  apply le_trans _ (constant (α:=Experiment N x X Q j) (1:ℝ)).le
  apply mono
  intro z
  unfold flag
  split <;> norm_num

omit [Fintype I] [Nonempty I] [Nonempty ↥X] [DecidableEq I] [DecidableEq G] [Fintype G] in
theorem completion_exists (x : I → G) : ∃ complete : Matching I G → Equiv.Perm G,
    ∀ N, N.Valid x → Extends N x (complete N) := by
  have line (N : Matching I G) : ∃ σ, N.Valid x → Extends N x σ := by
    by_cases ok : N.Valid x
    · obtain ⟨σ,ext⟩ := extension ok
      exact ⟨σ,fun _ => ext⟩
    exact ⟨Equiv.refl _,fun h => (ok h).elim⟩
  choose complete proof using line
  exact ⟨complete,proof⟩

theorem prepared_batch (ok : M.Valid x) (dis : Disjoint M.used X)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w)
    (room : 4*(j+1) ≤ M.holes.card) (qp : 0 < Q) (rp : 0 < r) (cp : 0 < C)
    (budget : Virtual.Budget (Fintype.card G) M.holes.card (M.holes.card*Q)
      (Few.spectral M.holes.card w) d (j+1) r)
    (few : Smooth.Exceptions (law (values x X)) D) (time : Fintype.card G ≤ 2^j)
    (energy : (Q:ℝ)^2 * ((M.holes.card^2 + Few.spectral M.holes.card w*(1+2*D.card)) /
        (Fintype.card G:ℝ)) + M.holes.card*Q ≤ C*(M.holes.card*(Q:ℝ)))
    (losses : errorRate j M.holes.card (Fintype.card G) X.card ≤ 1/16)
    (loads : (X.card + (Fintype.card G:ℝ)) *
      Real.exp (2*intensity M.holes.card X.card Q j-d) ≤ 1/8)
    {complete : Matching I G → Equiv.Perm G}
    (ext : ∀ N, N.Valid x → Extends N x (complete N)) :
    forecast x (failure x X Q j C d r complete) (Few.steps M.holes.card w) M ≤ 1/2 := by
  have mp : 0 < M.holes.card := by omega
  let B := Few.spectral M.holes.card w
  let steps := Few.steps M.holes.card w
  have bound (N : Matching I G) (valid : N.Valid x) (used : N.used = M.used) :
      failure x X Q j C d r complete N ≤ 3/8 + flag (¬ Prepared N x B) := by
    by_cases good : Prepared N x B
    · have eq : N.holes.card = M.holes.card := by
        rw [valid.card_holes,ok.card_holes,used]
      rw [flag_not (not_not.mpr good),add_zero]
      exact short_batch valid (ext N valid) (by rwa [used]) (by rwa [eq]) qp rp cp
        good.1 good.2 (by rwa [eq]) few time (by rwa [eq]) (by rwa [eq]) (by rwa [eq])
    rw [flag_of good]
    exact (failure_le_one _ _ _ _ _ _ _ _ _).trans (by norm_num)
  have all := Append.compare_used ok bound steps
  rw [forecast_add,Append.forecast_const ok mp] at all
  have tail := preparation ok mp big lo
  unfold B steps at all
  linarith only [tail,all]

end ModularGame.Samples
