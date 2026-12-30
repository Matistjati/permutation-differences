import ModularGame.Convolution.Approx

/-!
# Forward and adjoint factorization

Matrix entries are a proof device. The two factorizations index
each intermediate array by a digit and a character of the previous
group, so a complete matrix never needs to be stored.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Convolution
universe u

abbrev Transform (G : Type*) [AddCommGroup G] := Dual G → G → ℂ

variable {G K : Type u} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
  {h c d : ℕ}

def dft (G : Type*) [AddCommGroup G] : Transform G := fun χ x => χ x

def forward (A : Transform G) (f : G → ℂ) (χ : Dual G) := ∑ x, A χ x * f x

def adjoint (A : Transform G) (f : Dual G → ℂ) (x : G) := ∑ χ, conj (A χ x) * f χ

theorem single_forward (one : Fintype.card G=1) (f : G → ℂ) (χ : Dual G) :
    forward (dft G) f χ = f 0 := by
  let : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp one.le
  rw [forward,Fintype.sum_subsingleton _ 0]
  simp [dft,AddChar.map_zero_eq_one]

theorem single_adjoint (one : Fintype.card G=1) (f : Dual G → ℂ) (x : G) :
    adjoint (dft G) f x = f 0 := by
  let : Subsingleton (Dual G) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp [Dual,one])
  rw [adjoint,Fintype.sum_subsingleton _ 0]
  simp [dft]

namespace Step
variable (E : Step G K d)

def combine (A : Transform K) (B : Dual K → Block d) : Transform G :=
  fun ψ x =>
    let r := E.rows.symm ψ
    let j := E.table.symm x
    (B r.1).entry r.2 j.1 * A r.1 j.2

theorem combine_eq (A : Transform K) (B : Dual K → Block d)
    (χ : Dual K) (t j : Fin d) (x : K) :
    E.combine A B (E.rows (χ,t)) (E.table (j,x)) = (B χ).entry t j * A χ x := by
  simp [combine]

theorem factor_forward (A : Transform K) (B : Dual K → Block d)
    (f : G → ℂ) (χ : Dual K) (t : Fin d) :
    forward (E.combine A B) f (E.rows (χ,t)) =
      ∑ j, (B χ).entry t j * forward A (fun x => f (E.table (j,x))) χ := by
  unfold forward
  rw [← Equiv.sum_comp E.table,Fintype.sum_prod_type]
  simp only [E.combine_eq,mul_sum,mul_assoc]

theorem factor_adjoint (A : Transform K) (B : Dual K → Block d)
    (f : Dual G → ℂ) (j : Fin d) (x : K) :
    adjoint (E.combine A B) f (E.table (j,x)) =
      adjoint A (fun χ => ∑ t, (B χ).rev.entry j t * f (E.rows (χ,t))) x := by
  unfold adjoint
  rw [← Equiv.sum_comp E.rows,Fintype.sum_prod_type]
  simp only [E.combine_eq,map_mul,Block.reverse,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Step

namespace Ladder
def matrix (L : Ladder G h c) (p : ℕ) : Transform G := by
  induction L with
  | base _ => exact dft _
  | more _ E ih => exact E.combine ih (E.prepare p)

theorem matrix_more (L : Ladder K h c) (E : Step G K d) (p : ℕ) :
    (L.more E).matrix p = E.combine (L.matrix p) (E.prepare p) := rfl

theorem matrix_bound (L : Ladder G h c) (p : ℕ) (χ : Dual G) (x : G) :
    Near p (3*h) (χ x) (L.matrix p χ x) := by
  induction L with
  | @base G _ _ one =>
    let : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp one.le
    change Near p 0 (χ x) (χ x)
    rw [Subsingleton.elim x 0,χ.map_zero_eq_one]
    exact exact_one _
  | @more G K _ _ _ _ h c d prev E ih =>
    obtain ⟨⟨φ,t⟩,rfl⟩ := E.rows.surjective χ
    obtain ⟨⟨j,y⟩,rfl⟩ := E.table.surjective x
    rw [show 3*(h+1)=3+3*h by omega,matrix_more,E.combine_eq,E.row_block]
    exact (E.prepared_near p φ t j).mul (ih φ y)

end Ladder
end ModularGame.Convolution
