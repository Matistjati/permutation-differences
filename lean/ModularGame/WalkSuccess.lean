import ModularGame.SampleSupport
import ModularGame.WalkLoad

/-!
# A joint bound for the common reflection and all label packets

The data entering the second reflection consist of distinct usable
endpoints, with a bound on resource usage before any discards.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Smooth

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {R : Finset G} {E : Finset (AddChar G ℂ)} {x : α → G}
  {Q j : ℕ} {B C d : ℝ} {σ : Equiv.Perm G}

def surviving (σ : Equiv.Perm G) (x : α → G) (h : G) (z : Draws α R Q j) :=
  (survivors σ x h z).image (fun i => walks R Q j σ x h i (z i))

def Ready (σ : Equiv.Perm G) (x : α → G) (h : G) (z : Draws α R Q j) (C d : ℝ) :=
  Low (uses R Q j σ x h) d z ∧
  R.card * (Q:ℝ) ≤ 32*C*(surviving σ x h z).card

omit [Fintype α] [Nonempty α] in
theorem enough (pos : 0 < R.card*(Q:ℝ)) (h : G) (z : Draws α R Q j)
    (low : Low (uses R Q j σ x h) d z)
    (kept : loss σ x h z ≤ R.card*(Q:ℝ)/2)
    (rare : quad (counts (walks R Q j σ x h) z) ≤ 8*C*(R.card*(Q:ℝ))) :
    Ready σ x h z C d := by
  have n : R.card*(Q:ℝ) ≤ 2*(survivors σ x h z).card := by
    linarith only [loss_eq σ x h z,kept]
  have upper := support_bound _ _ _ pos n rare
  rw [show (4:ℝ)*(8*C) = 32*C by ring] at upper
  exact ⟨low,upper⟩

omit [DecidableEq G] [AddCommGroup G] [Nonempty α] in
theorem two_markov (f : G → α → ℝ) (nn : ∀ h z, 0 ≤ f h z)
    (cp : 0 < C) (bound : avg (fun h => avg (f h)) ≤ C/8) :
    avg (fun h => avg (fun z => flag (C < f h z))) ≤ 1/8 := by
  have le := mono (fun h => markov (f h) (nn h) cp)
  apply le.trans
  rw [show (fun h => avg (f h) / C) = (fun h => avg (f h)*C⁻¹)
    by ext; simp [div_eq_mul_inv],right,← div_eq_mul_inv,div_le_iff₀ cp]
  linarith only [bound]

theorem spread_success (spread : Spread (law x) E j)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B)
    (pos : 0 < R.card*(Q:ℝ)) (cp : 0 < C)
    (energy : Q^2 * ((R.card^2 + B*(1+2*E.card))/(Fintype.card G:ℝ)) + R.card * Q ≤
      C*(R.card*Q))
    (losses : errorRate j R.card (Fintype.card G) (Fintype.card α) ≤ 1/16)
    (loads : (Fintype.card α + (Fintype.card G:ℝ)) *
      Real.exp (2*intensity R.card (Fintype.card α) Q j-d) ≤ 1/8)
    (σ : Equiv.Perm G) :
    avg (fun h => avg (fun z : Draws α R Q j => flag (¬ Ready σ x h z C d))) ≤ 3/8 := by
  let N := R.card * (Q:ℝ)
  let Y (h : G) (z : Draws α R Q j) := quad (counts (walks R Q j σ x h) z)
  have tail : avg (fun h => avg (fun z => flag (8*C*N < Y h z))) ≤ 1/8 := by
    refine two_markov Y (fun _ _ => quad_nn _) (by unfold N; positivity) ?_
    have h := (spread_collisions spread flat bp Q σ).trans energy
    unfold Y N
    linarith only [h]
  have dropped : avg (fun h => avg (fun z : Draws α R Q j =>
      flag (N/2 < loss σ x h z))) ≤ 1/8 := by
    refine two_markov (fun h z => loss σ x h z)
      (fun _ _ => sum_nonneg fun _ _ => flag_nn _) (by unfold N; positivity) ?_
    have h := (walk_loss R Q j σ x).trans (mul_le_mul_of_nonneg_left losses pos.le)
    unfold N
    linarith only [h]
  have overloaded := (simultaneous R Q j σ x d).trans loads
  have line (h : G) (z : Draws α R Q j) : flag (¬ Ready σ x h z C d) ≤
      flag (¬ Low (uses R Q j σ x h) d z) + flag (N/2 < loss σ x h z) +
      flag (8*C*N < Y h z) := by
    unfold flag
    split_ifs <;> norm_num
    rename_i bad low small few'
    exact bad (enough pos h z low (not_lt.mp small) (not_lt.mp few'))
  have all := mono (fun h => mono (line h))
  simp only [add] at all
  linarith only [all,overloaded,dropped,tail]

theorem walk_success (few : Exceptions (law x) E) (time : Fintype.card G ≤ 2^j)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B)
    (pos : 0 < R.card*(Q:ℝ)) (cp : 0 < C)
    (energy : Q^2 * ((R.card^2 + B*(1+2*E.card))/(Fintype.card G:ℝ)) + R.card * Q ≤
      C*(R.card*Q))
    (losses : errorRate j R.card (Fintype.card G) (Fintype.card α) ≤ 1/16)
    (loads : (Fintype.card α + (Fintype.card G:ℝ)) *
      Real.exp (2*intensity R.card (Fintype.card α) Q j-d) ≤ 1/8)
    (σ : Equiv.Perm G) :
    avg (fun h => avg (fun z : Draws α R Q j => flag (¬ Ready σ x h z C d))) ≤ 3/8 :=
  spread_success (few.spread (law_kernel x) time) flat bp pos cp energy losses loads σ

end ModularGame.Samples
