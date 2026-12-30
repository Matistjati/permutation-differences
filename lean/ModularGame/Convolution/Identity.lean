import ModularGame.Convolution.Transform

/-!
# Exact convolution and Fourier synthesis

Expand one output coordinate of the unnormalised adjoint applied
to the pointwise product of two transforms. Orthogonality leaves
exactly the pairs adding to that coordinate, each N times.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G]

def conv {A : Type*} [Semiring A] (f g : G → A) (z : G) := ∑ x, f x*g (z-x)

def synth (A : Transform G) (f g : G → ℂ) :=
  adjoint A (fun χ => forward A f χ * forward A g χ)

def triple (A : Transform G) (χ : Dual G) (x y z : G) :=
  conj (A χ z) * (A χ x * A χ y)

theorem expand (A : Transform G) (f g : G → ℂ) (z : G) :
    synth A f g z = ∑ χ : Dual G, ∑ x, ∑ y, triple A χ x y z * (f x*g y) := by
  unfold synth adjoint forward
  apply sum_congr rfl
  intro χ _
  simp only
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun y _ => by unfold triple; ring

theorem triple_exact (χ : Dual G) (x y z : G) :
    triple (dft G) χ x y z=χ (x+y-z) := by
  unfold triple dft
  rw [← χ.map_add_eq_mul,show χ (x+y)=χ (x+y-z)*χ z from
    by rw [← χ.map_add_eq_mul,sub_add_cancel],mul_comm, mul_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,χ.norm_apply]
  simp

theorem synthesis (f g : G → ℂ) (z : G) :
    synth (dft G) f g z = Fintype.card G*conv f g z := by
  classical
  rw [expand,sum_comm,conv,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have line (y : G) : (∑ χ : Dual G, triple (dft G) χ x y z * (f x*g y)) =
      if z-x=y then Fintype.card G*(f x*g y) else 0 := by
    simp only [triple_exact,← sum_mul,AddChar.sum_apply_eq_ite]
    have eq : x+y-z=0 ↔ z-x=y := by rw [sub_eq_zero,sub_eq_iff_eq_add',eq_comm]
    simp [eq,ite_mul]
  simp only [line,sum_ite_eq,mem_univ,ite_true]

def liftInt (f : G → ℤ) := fun x => (f x : ℂ)

theorem synthesis_int (f g : G → ℤ) (z : G) :
    synth (dft G) (liftInt f) (liftInt g) z =
      ((Fintype.card G:ℤ)*conv f g z:ℤ) := by
  rw [synthesis]
  simp [conv,liftInt]

end ModularGame.Convolution
