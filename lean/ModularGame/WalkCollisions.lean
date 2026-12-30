import ModularGame.WalkLaw
import ModularGame.WalkSpread

/-!
# Second moment of endpoint counts over all sampled walks

There are Q walks from each reflected unused destination. Draw all
labels independently with replacement. Average over those draws and
the common reflection, which is chosen after fixing the completion.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Samples
open Smooth

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {R : Finset G} {E : Finset (AddChar G ℂ)} {x : α → G}
  {j : ℕ} {B : ℝ}

abbrev Index (R : Finset G) (Q : ℕ) := ↥R × Fin Q

abbrev Packet (α : Type*) (j : ℕ) := Fin (j+1) → α

abbrev Draws (α : Type*) (R : Finset G) (Q j : ℕ) := Index R Q → Packet α j

def walks (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G) (x : α → G) (h : G)
    (i : Index R Q) : Packet α j → G :=
  endpoint σ x (h-i.1.val) j

theorem reflected_row (R : Finset G) (A : Matrix G G ℝ) (h w : G) :
    started R A h w = ∑ z ∈ R, A (h-z) w := by
  change ∑ t, Mixing.mask R (h-t) * A t w = _
  rw [← Equiv.sum_comp (Equiv.subLeft h) (fun t => Mixing.mask R (h-t) * A t w)]
  simp [Mixing.mask]

theorem expected_counts (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G)
    (x : α → G) (h w : G) :
    meanCounts (walks R Q j σ x h) w = Q * started R (short (law x) σ j) h w := by
  rw [meanCounts,Fintype.sum_prod_type,reflected_row]
  simp only [walks,walk_law,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  exact congrArg ((Q:ℝ) * ·) (sum_coe_sort R fun z => short (law x) σ j (h-z) w)

theorem conditional (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G)
    (x : α → G) (h : G) :
    avg (fun z => quad (counts (walks R Q j σ x h) z)) ≤
      Q^2 * quad (started R (short (law x) σ j) h) + R.card * Q := by
  apply (collisions _).trans_eq
  simp only [quad_sum,expected_counts,mul_pow,← mul_sum,Index,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_fin,Nat.cast_mul]

theorem spread_collisions (spread : Spread (law x) E j)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B)
    (Q : ℕ) (σ : Equiv.Perm G) :
    avg (fun h => avg (fun z => quad (counts (walks R Q j σ x h) z))) ≤
      Q^2 * ((R.card^2 + B*(1+2*E.card))/(Fintype.card G:ℝ)) + R.card * Q := by
  have bound := mono (conditional R Q j σ x)
  rw [add,constant,scale] at bound
  exact bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (spread.reflected (law_kernel x) σ flat bp) (by positivity)) _)

theorem walk_collisions (few : Exceptions (law x) E) (time : Fintype.card G ≤ 2^j)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B)
    (Q : ℕ) (σ : Equiv.Perm G) :
    avg (fun h => avg (fun z => quad (counts (walks R Q j σ x h) z))) ≤
      Q^2 * ((R.card^2 + B*(1+2*E.card))/(Fintype.card G:ℝ)) + R.card * Q :=
  spread_collisions (few.spread (law_kernel x) time) flat bp Q σ

end ModularGame.Samples
