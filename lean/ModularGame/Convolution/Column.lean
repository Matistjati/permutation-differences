import ModularGame.Convolution.Ladder

/-!
# Appending the padding modulus to a subgroup chain
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

variable {K : Type*} [AddCommGroup K] [Fintype K] {h c : ℕ}

def cyclic (d : ℕ) [NeZero d] : Fin d ≃ ZMod d where
  toFun i := (i.val:ZMod d)
  invFun x := ⟨x.val,x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

def column (K : Type*) [AddCommGroup K] (k : ℕ) [NeZero k] :
    Step (ZMod (2*k) × K) K (2*k) where
  two := by have := NeZero.pos k; omega
  incl := AddMonoidHom.inr _ _
  g := (1,0)
  carry := 0
  wrap := by
    rw [Prod.smul_mk,nsmul_eq_mul,mul_one,ZMod.natCast_self,smul_zero]
    rfl
  table := (cyclic _).prodCongr (Equiv.refl _)
  entry := by
    intro i x
    rw [Prod.smul_mk,nsmul_eq_mul,mul_one,smul_zero]
    simp [cyclic]

theorem column_size (K : Type*) [Fintype K] (k : ℕ) [NeZero k] :
    Fintype.card (ZMod (2*k) × K) = 2*(k*Fintype.card K) := by
  rw [Fintype.card_prod,ZMod.card,mul_assoc]

def Ladder.column (L : Ladder K h c) (k : ℕ) [NeZero k] :
    Ladder (ZMod (2*k) × K) (h+1) (c+Fintype.card (ZMod (2*k) × K)) :=
  L.more (Convolution.column K k)

end ModularGame.Convolution
