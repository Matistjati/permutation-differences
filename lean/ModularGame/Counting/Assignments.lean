import ModularGame.Counting.Mean
import ModularGame.Energy

/-!
# Assigning indexed occurrences to pairs with the required sums

An assignment is a family of independent bijections between the
fibers. This also handles values of multiplicity zero.
-/
open Finset
noncomputable section
namespace ModularGame.Counting

variable {I K G : Type*} {x : I → G} {y : K → G}

abbrev Slice (x : I → G) (v : G) := {i : I // x i = v}

abbrev Assignment (x : I → G) (y : K → G) := {a : I ≃ K // ∀ i, y (a i) = x i}

def split (a : Assignment x y) (v : G) : Slice x v ≃ Slice y v where
  toFun i := ⟨a.val i.val,(a.property i.val).trans i.property⟩
  invFun j := ⟨a.val.symm j.val,by rw [← a.property,Equiv.apply_symm_apply,j.property]⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

def join (f : ∀ v, Slice x v ≃ Slice y v) : Assignment x y :=
  ⟨(Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv y)),
    fun i => (f (x i) ⟨i,rfl⟩).property⟩

def families (x : I → G) (y : K → G) :
    Assignment x y ≃ (∀ v, Slice x v ≃ Slice y v) where
  toFun := split
  invFun := join
  left_inv _ := Subtype.ext (Equiv.ext (fun _ => rfl))
  right_inv f := by
    funext v
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

variable [Fintype I] [Fintype K] [DecidableEq G]

theorem slice_card (x : I → G) (v : G) : Fintype.card (Slice x v) = freq univ x v :=
  Fintype.card_subtype (fun i => x i = v)

theorem same_counts (a : Assignment x y) (v : G) : freq univ x v = freq univ y v := by
  rw [← slice_card,← slice_card]
  exact Fintype.card_congr (split a v)

variable [Fintype G]

theorem assignments (same : ∀ v, freq univ x v = freq univ y v) :
    Nat.card (Assignment x y) = ∏ v, (freq univ x v).factorial := by
  classical
  rw [Nat.card_congr (families x y),Nat.card_pi]
  apply prod_congr rfl
  intro v _
  let f : Slice x v ≃ Slice y v :=
    Fintype.equivOfCardEq (by rw [slice_card,slice_card,same])
  rw [Nat.card_eq_fintype_card,Fintype.card_equiv f,slice_card]

end ModularGame.Counting
