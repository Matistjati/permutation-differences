import ModularGame.WalkEnergy
import ModularGame.BallFourier

/-!
# A common row condition for sampled walks

The remaining collision and packing estimates need an upper bound
for the squared norm of every conditional row. Either the fixed
spectral cutoff or a near-unit estimate suffices.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {μ : G → ℝ} {s j r : ℕ} {R S : Finset G}
  {E : Finset (AddChar G ℂ)} {B K ε : ℝ}

def Spread (μ : G → ℝ) (E : Finset (AddChar G ℂ)) (j : ℕ) :=
  ∀ (σ : Equiv.Perm G) (i : G),
    quad ((short μ σ j).row i) ≤ (1+2*E.card)/(Fintype.card G:ℝ)

theorem Exceptions.spread (q : Flow.Kernel s μ) (few : Exceptions μ E)
    (time : Fintype.card G ≤ 2^j) : Spread μ E j :=
  few.row_bound q time

theorem Weak.spread (q : Flow.Kernel s μ) (few : Weak μ ε E)
    (time : (Fintype.card G:ℝ) ≤ Real.exp (j*ε)) : Spread μ E j := by
  intro σ i
  have bi := jump_bi q
  have law : Subprob ((Smooth.jump μ).row i) := ⟨bi.nn i,(bi.row i).le⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),mul_comm,short,row_mul_eq_vecMul_row]
  exact (few.mix q σ law time).trans (by linarith [Nat.cast_nonneg (α:=ℝ) E.card])

theorem Spread.reflected (q : Flow.Kernel s μ) (spread : Spread μ E j)
    (σ : Equiv.Perm G) (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B) :
    (∑ h, quad (started R (short μ σ j) h))/(Fintype.card G:ℝ) ≤
      (R.card^2 + B*(1+2*E.card))/(Fintype.card G:ℝ) := by
  have m := short_bi q σ j
  have upper := virtual_energy flat bp m.nn (fun k => (m.col k).le) (spread σ)
  exact upper.trans_eq (by ring)

theorem ball_spread (q : Flow.Kernel s μ) (kp : 0 ≤ K) (ep : 0 ≤ ε) (es : ε ≤ 1)
    (mass : ∀ a ∈ S, 1 ≤ K*μ a) (size : 16*(r:ℝ)^2*K*ε ≤ 1)
    (time : (Fintype.card G:ℝ) ≤ Real.exp (j*ε)) :
    ∃ E, Spread μ E j ∧ E.card * (Flow.ball S r).card ≤ 4 * Fintype.card G := by
  obtain ⟨E,weak,bound⟩ := ball_exceptions q kp ep es mass size
  exact ⟨E,weak.spread q time,bound⟩

theorem ball_mix (q : Flow.Kernel s μ) (kp : 0 ≤ K) (ep : 0 ≤ ε) (es : ε ≤ 1)
    (mass : ∀ a ∈ S, 1 ≤ K*μ a) (size : 16*(r:ℝ)^2*K*ε ≤ 1)
    (time : (Fintype.card G:ℝ) ≤ Real.exp (j*ε))
    (σ : Equiv.Perm G) {v : G → ℝ} (law : Subprob v) :
    (Flow.ball S r).card * quad (v ᵥ* (step μ σ)^j) ≤ 5 := by
  obtain ⟨E,weak,bound⟩ := ball_exceptions q kp ep es mass size
  have le : (E.card:ℝ) * (Flow.ball S r).card ≤ 4 * Fintype.card G := by exact_mod_cast bound
  have small : ((Flow.ball S r).card:ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ _
  have low := mul_le_mul_of_nonneg_right (weak.mix q σ law time)
    (Nat.cast_nonneg (α:=ℝ) (Flow.ball S r).card)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α:=G)))
  linarith only [low,le,small]

end ModularGame.Smooth
