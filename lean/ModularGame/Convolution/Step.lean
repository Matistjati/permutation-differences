import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Adjoining a cyclic quotient

The group need not split as a product. In digit coordinates the one
extra relation is d times the new generator equals a carry in the
old group. The digit table is a bijection, not a homomorphism.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

structure Step (G K : Type*) [AddCommGroup G] [AddCommGroup K] (d : ℕ) where
  two : 2 ≤ d
  incl : K →+ G
  g : G
  carry : K
  wrap : d • g = incl carry
  table : Fin d × K ≃ G
  entry : ∀ i x, table (i,x) = i.val • g + incl x

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] {d : ℕ}

namespace Step
variable (E : Step G K d)

theorem card [Fintype G] [Fintype K] (E : Step G K d) :
    Fintype.card G = d * Fintype.card K := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr E.table.symm

theorem grow [Fintype G] [Fintype K] (E : Step G K d) :
    2*Fintype.card K ≤ Fintype.card G := by rw [E.card]; exact Nat.mul_le_mul_right _ E.two

theorem injective (E : Step G K d) : Function.Injective E.incl := by
  intro x y h
  let i : Fin d := ⟨0,by have := E.two; omega⟩
  have eq : E.table (i,x)=E.table (i,y) := by rw [E.entry,E.entry,h]
  exact congrArg Prod.snd (E.table.injective eq)

theorem minimal (E : Step G K d) (i : ℕ) (positive : 0 < i)
    (x : K) (hit : i • E.g = E.incl x) : d ≤ i := by
  by_contra! less
  let j : Fin d := ⟨i,less⟩
  let z : Fin d := ⟨0,by omega⟩
  have eq : E.table (j,0)=E.table (z,x) := by simp [E.entry,j,z,hit]
  have same : i=0 := congrArg (fun p => p.1.val) (E.table.injective eq)
  omega

end Step

namespace Build
variable [Fintype G] (H : AddSubgroup G) (g : G)

abbrev nextGroup := H ⊔ AddSubgroup.zmultiples g
def period := addOrderOf (QuotientAddGroup.mk' H g)

theorem outside (new : g ∉ H) : 2 ≤ period H g := by
  have hp := addOrderOf_pos (QuotientAddGroup.mk' H g)
  have no : QuotientAddGroup.mk' H g ≠ 0 :=
    (QuotientAddGroup.eq_zero_iff g).not.mpr new
  have eq := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk' H g)
  unfold period
  by_contra! lt
  rw [show addOrderOf (QuotientAddGroup.mk' H g)=1 by omega,one_smul] at eq
  contradiction

omit [Fintype G] in
theorem wrap : period H g • g ∈ H := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' H (period H g • g)=0
  rw [map_nsmul]
  exact addOrderOf_nsmul_eq_zero _

def row (x : Fin (period H g) × H) : nextGroup H g :=
  ⟨x.1.val • g + x.2, (nextGroup H g).add_mem
    ((nextGroup H g).nsmul_mem (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g)) _)
    (AddSubgroup.mem_sup_left x.2.property)⟩

omit [Fintype G] in
theorem one_to_one : Function.Injective (row H g) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e : i.val • g + x.val = j.val • g + y.val := congrArg Subtype.val h
  let p := QuotientAddGroup.mk' H
  have he := congrArg p e
  have hx : p x.val=0 := (QuotientAddGroup.eq_zero_iff _).mpr x.property
  have hy : p y.val=0 := (QuotientAddGroup.eq_zero_iff _).mpr y.property
  rw [map_add,map_nsmul,hx,add_zero,map_add,map_nsmul,hy,add_zero] at he
  have eq : i=j := Fin.ext (nsmul_injOn_Iio_addOrderOf i.isLt j.isLt he)
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel e))

theorem onto : Function.Surjective (row H g) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  let p := QuotientAddGroup.mk' H
  have hp : (0:ℤ) < period H g := by
    exact_mod_cast (show 0 < period H g from addOrderOf_pos _)
  let i : Fin (period H g) :=
    ⟨(m % period H g).toNat,by have := Int.emod_lt_of_pos m hp; omega⟩
  have red : (i.val:ℤ)=m % period H g := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  have eq : m • p g = i.val • p g := by
    rw [← natCast_zsmul,zsmul_eq_zsmul_iff_modEq,red]
    exact (Int.emod_emod _ _).symm
  have sub : m • g-i.val • g ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change p (m • g - i.val • g)=0
    rw [map_sub,map_zsmul,map_nsmul,eq,sub_self]
  refine ⟨(i,⟨y+(m • g - i.val • g),H.add_mem hy sub⟩),Subtype.ext ?_⟩
  change i.val • g + (y+(m • g-i.val • g)) = y + m • g
  abel

def join (new : g ∉ H) : Step (nextGroup H g) H (period H g) where
  two := outside H g new
  incl := AddSubgroup.inclusion le_sup_left
  g := ⟨g,AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g)⟩
  carry := ⟨_,wrap H g⟩
  wrap := Subtype.ext rfl
  table := Equiv.ofBijective (row H g) ⟨one_to_one H g,onto H g⟩
  entry := fun _ _ => Subtype.ext rfl

end Build
end ModularGame.Convolution
