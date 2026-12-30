import ModularGame.OwnerExpectation

/-!
# Simultaneous guarantee for any later completion

The same event permits discarding stale records, choosing the
permutation after all collection steps, and making an optional
final doubly stochastic transition.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth
open Many Many.State

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {X Y U : Finset G} {S : State I G} {x : I → G} {M : Matching I G}
  {m k j Δ s : ℕ} {b J : ℝ} {μ : G → ℝ}

def Good (x : I → G) (X Y : Finset G) (μ : G → ℝ) (J : ℝ)
    (k Δ : ℕ) (b : ℝ) (S : State I G) :=
  S.Quality x X Y k Δ ∧
  ∀ (σ : Equiv.Perm G) (u : G → ℝ), (∀ i, 0 ≤ u i) → (∀ i, u i ≤ histogram S X Y i) →
    ∀ Z : Matrix G G ℝ, Bi Z →
      quad ((u ᵥ* resolvent (step μ σ) J) ᵥ* Z) ≤ 10*k*unit (Fintype.card G) k b

open scoped Classical in
def failure (x : I → G) (X Y : Finset G) (μ : G → ℝ) (J : ℝ)
    (k Δ : ℕ) (b : ℝ) (S : State I G) : ℝ :=
  if Good x X Y μ J k Δ b S then 0 else 1

theorem majorant {f g h : State I G → ℝ} {a : ℝ}
    (le : ∀ S, a*f S ≤ a*g S + h S) (x : I → G) (U : Finset G) (j : ℕ) (S : State I G) :
    a * forecast x U f j S ≤ a * forecast x U g j S + forecast x U h j S := by
  induction j generalizing S with
  | zero => exact le S
  | succ j ih =>
    have t := sum_le_sum (s:=S.pool U) (fun p _ => ih (S.next x p))
    rw [sum_add_distrib,← mul_sum,← mul_sum] at t
    rw [forecast,forecast,forecast,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right t (by positivity)

open scoped Classical in
theorem probability (q : Flow.Kernel s μ) (jp : 0 ≤ J) (bp : 0 < b)
    (bound : RowBound (control (jump μ) J) X Y b)
    (ok : M.Valid x) (sub : U ⊆ M.holes) (protect : 4*U.card ≤ M.holes.card)
    (xp : 0 < X.card) (yp : 0 < Y.card) (kp : 0 < k)
    (small : 40*k ≤ M.holes.card) (sparse : Sparse Y Δ) :
    forecast x U (failure x X Y μ J k Δ b) k (init M) ≤ 3/5 := by
  let z := 10*k*unit (Fintype.card G) k b
  let K := control (jump μ) J
  have bi : Bi K := (jump_bi q).control_bi jp
  have zp : 0 < z := by unfold z unit; positivity
  have le (S : State I G) : z*failure x X Y μ J k Δ b S ≤
      z*failed x X Y k Δ S + score K X Y S := by
    have low : 0 ≤ score K X Y S := bi.form_nn (normalize_nn _ _ _)
    by_cases good : S.Quality x X Y k Δ
    · rw [failed,ite_eq_left good,mul_zero,zero_add,failure]
      split
      · rwa [mul_zero]
      next bad =>
        rw [mul_one]
        apply le_of_not_ge
        intro h
        exact bad ⟨good,fun σ _ nn cap _ last =>
          (comparison_append q jp σ nn cap last).trans h⟩
    · rw [failed,ite_eq_right good,mul_one,failure]
      split <;> first | rw [mul_zero]; exact add_nonneg zp.le low | rw [mul_one]; exact le_add_of_nonneg_right low
  have h := majorant le x U k (init M)
  have old := State.probability ok sub protect xp yp kp small sparse
  have est := expectation bi bound ok sub (by omega : 2*(U.card+k) ≤ M.holes.card) xp yp
  apply le_of_mul_le_mul_left _ zp
  have eq : z = 10*(k*unit (Fintype.card G) k b) := by unfold z; ring
  linarith only [h,mul_le_mul_of_nonneg_left old zp.le,est,eq]

end ModularGame.Smooth
