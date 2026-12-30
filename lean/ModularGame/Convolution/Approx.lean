import ModularGame.Convolution.Chirp
import ModularGame.Convolution.RootBits

/-!
# Entrywise precision for the digit blocks

An entry of the transform is a product of three unit complex
numbers per cyclic level. Tracking this product avoids a loss of
the group order for each approximation step.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Convolution

def eps (p : ℕ) := 1/(2:ℝ)^p

theorem eps_pos (p : ℕ) : 0 < eps p := by unfold eps; positivity

theorem eps_le (p : ℕ) : eps p ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

structure Near (p k : ℕ) (u z : ℂ) : Prop where
  unit : ‖u‖=1
  box : Box ((p+2)*k) k z
  error : ‖z-u‖ ≤ (2^k-1)*eps p

variable {p k l d : ℕ} {u z v y : ℂ}

theorem exact_one (p : ℕ) : Near p 0 1 1 :=
  ⟨norm_one,⟨by rw [mul_zero]; exact scaled_one,by simp⟩,by simp⟩

theorem near_root (p : ℕ) (dp : 0 < d) (i : ℕ) :
    Near p 1 (ω d^i) (approxRoot p d i) := by
  have bound : ‖approxRoot p d i - ω d^i‖ ≤ eps p := approxRoot_error p dp i
  have norm : ‖ω d^i‖=1 := by rw [norm_pow,ω_norm,one_pow]
  refine ⟨norm,⟨by rw [mul_one]; exact scaled_grid _ _,?_⟩,by norm_num; exact bound⟩
  apply (norm_le_norm_sub_add _ (ω d^i)).trans
  rw [norm,pow_one]
  linarith only [bound,eps_le p]

theorem Near.mul (x : Near p k u z) (w : Near p l v y) : Near p (k+l) (u*v) (z*y) := by
  refine ⟨by rw [norm_mul,x.unit,w.unit,one_mul],by rw [mul_add]; exact x.box.mul w.box,?_⟩
  rw [show z*y-u*v=z*(y-v)+(z-u)*v by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,w.unit,mul_one]
  apply (add_le_add (mul_le_mul x.box.2 w.error (norm_nonneg _) (by positivity)) x.error).trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem Near.conj (h : Near p k u z) : Near p k (conj u) (conj z) := by
  exact ⟨by simpa using h.unit,h.box.conj,by rw [← map_sub,Complex.norm_conj]; exact h.error⟩

theorem Near.inv (h : Near p k u z) : Near p k (u⁻¹) (conj z) := by
  have id : u * conj u=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit]; simp
  rw [inv_eq_of_mul_eq_one_right id]
  exact h.conj

structure Prepared (p : ℕ) (A : Block d) : Prop where
  pre : ∀ j, Box (p+2) 1 (A.pre j)
  mid : ∀ j, Box (p+2) 1 (A.mid j)
  post : ∀ j, Box (p+2) 1 (A.post j)

theorem Prepared.reverse {A : Block d} (h : Prepared p A) : Prepared p A.rev :=
  ⟨fun j => (h.post j).conj,fun _ => (h.mid _).conj,fun j => (h.pre j).conj⟩

namespace Step
variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [Fintype K] (E : Step G K d)

def prepare (p : ℕ) (χ : Dual K) : Block d where
  pre j := approxRoot p (2*(d*Fintype.card K))
    (2*E.twistCode χ*j.val+Fintype.card K*j.val^2)
  post t := approxRoot p (2*d) (t.val^2)
  mid r := conj (approxRoot p (2*d) (gap d r.val))

theorem prepared (p : ℕ) (χ : Dual K) : Prepared p (E.prepare p χ) := by
  have hp := E.dp
  constructor
  · intro j
    simpa only [prepare,mul_one] using (near_root p
      (show 0 < 2*(d*Fintype.card K) by positivity)
      (2*E.twistCode χ*j.val+Fintype.card K*j.val^2)).box
  · intro r
    simpa only [prepare,mul_one] using (near_root p (show 0 < 2*d by positivity) (gap d r.val)).conj.box
  intro t
  simpa only [prepare,mul_one] using (near_root p (show 0 < 2*d by positivity) (t.val^2)).box

theorem prepared_near (p : ℕ) (χ : Dual K) (t j : Fin d) :
    Near p 3 ((bluestein d (E.twist χ)).entry t j) ((E.prepare p χ).entry t j) := by
  have hp := E.dp
  have dp : 0 < 2*d := by positivity
  rw [Block.entry,Block.entry,E.pre_angle]
  exact (near_root p dp (t.val^2)).mul ((near_root p
    (show 0 < 2*(d*Fintype.card K) by positivity)
    (2*E.twistCode χ*j.val+Fintype.card K*j.val^2)).mul
    (near_root p dp (gap d (ix t j).val)).inv)

end Step
end ModularGame.Convolution
