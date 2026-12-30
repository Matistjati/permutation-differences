import ModularGame.Convolution.Identity

/-!
# Folding a convolution back into the original group

Only sums of pairs in the two input supports have to be preserved.
The output map is allowed to be many-to-one. Equal output keys
are combined by addition.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

variable {X G : Type*} [Fintype X] [Fintype G] [AddCommGroup G] [DecidableEq G]

def fold (r : X → G) (f : X → ℤ) (z : G) := ∑ x, if r x=z then f x else 0

omit [Fintype G] [AddCommGroup G] in
theorem fold_map (r : X → G) (f : X → ℤ) (z : G) :
    fold r f z = ∑ x ∈ univ.filter (fun x => r x=z), f x := by rw [sum_filter]; rfl

theorem fold_pair (r s : X → G) (f g : X → ℤ) (z : G) :
    conv (fold r f) (fold s g) z =
      ∑ x, ∑ y, if r x+s y=z then f x*g y else 0 := by
  unfold conv fold
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_ite,mul_zero]
  have eq : s y=z-r x ↔ r x+s y=z := by rw [eq_sub_iff_add_eq']
  simp only [eq]

variable [AddCommGroup X]

omit [Fintype G] [AddCommGroup G] in
theorem fold_output (t : X → G) (f g : X → ℤ) (z : G) :
    fold t (conv f g) z = ∑ x, ∑ y, if t (x+y)=z then f x*g y else 0 := by
  unfold fold conv
  rw [show (∑ a, if t a=z then ∑ x, f x*g (a-x) else 0) =
    ∑ a, ∑ x, if t a=z then f x*g (a-x) else 0 by
      exact sum_congr rfl fun a _ => by by_cases h : t a=z <;> simp [h]]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simp

theorem folded_convolution (r s t : X → G) (f g : X → ℤ)
    (compatible : ∀ x y, f x ≠ 0 → g y ≠ 0 → t (x+y)=r x+s y) :
    fold t (conv f g)=conv (fold r f) (fold s g) := by
  funext z
  rw [fold_pair,fold_output]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases a : f x=0
  · simp [a]
  by_cases b : g y=0
  · simp [b]
  rw [compatible x y a b]

end ModularGame.Convolution
