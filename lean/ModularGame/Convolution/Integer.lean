import ModularGame.Convolution.Accuracy
import ModularGame.Convolution.Circuit

/-!
# Exact integer convolution, with total packed length

Use two forward transforms, one pointwise product and one adjoint
transform. All linear convolutions use signed integer packing.
Lengths count digits and bits allocated to the packed products.
The number of ordinary dyadic input and output slots outside the
products is linear in the total digit slots plus N.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {h c p a w : ℕ} {f g : G → ℤ}

def capacity (w a p : ℕ) := 2*w+1+3*w*den p+(2*a+3*w*growth w)

namespace Ladder

def product (L : Ladder G h c) (w p a : ℕ) (f g : G → ℤ) : Job G :=
  let X := L.run w p 0 a (liftInt f)
  let Y := L.run w p 0 a (liftInt g)
  let Z := L.back w p (2*(h*den p)) (2*(a+h*growth w)) (fun χ => X.value χ * Y.value χ)
  ⟨Z.value,X.slots+Y.slots+Z.slots,X.bits+Y.bits+Z.bits⟩

def compute (L : Ladder G h c) (w p a : ℕ) (f g : G → ℤ) (z : G) :=
  recover (Fintype.card G) ((L.product w p a f g).value z)

theorem product_report (L : Ladder G h c) (size : 2*Fintype.card G ≤ 2^w) (p : ℕ)
    (hf : Input a f) (hg : Input a g) :
    Report (3*h*den p) (2*a+3*h*growth w) w (144*h*Fintype.card G)
      (synth (L.matrix p) (liftInt f) (liftInt g)) (L.product w p a f g) := by
  let X := L.run w p 0 a (liftInt f)
  let Y := L.run w p 0 a (liftInt g)
  let Z := L.back w p (2*(h*den p)) (2*(a+h*growth w)) (fun χ => X.value χ * Y.value χ)
  have fx := L.run_valid size p hf.bound
  have fy := L.run_valid size p hg.bound
  have middle (χ : Dual G) :
      Box (2*(h*den p)) (2*(a+h*growth w)) (X.value χ * Y.value χ) := by
    simpa only [two_mul,zero_add] using (fx.box χ).mul (fy.box χ)
  have back := L.back_valid size p middle
  have qeq : 2*(h*den p)+h*den p=3*h*den p := by ring
  have aeq : 2*(a+h*growth w)+h*growth w=2*a+3*h*growth w := by ring
  rw [qeq,aeq] at back
  have exactZ (z : G) : Z.value z = synth (L.matrix p) (liftInt f) (liftInt g) z := by
    rw [show Z.value z = _ from back.exact z]
    simp only [X,Y,fx.exact,fy.exact,synth]
  refine ⟨exactZ,back.box,?_,?_⟩
  · change X.slots+Y.slots+Z.slots=_
    rw [show X.slots=_ from fx.slots,show Y.slots=_ from fy.slots,show Z.slots=_ from back.slots]
    ring
  change X.bits+Y.bits+Z.bits ≤ _
  have small : 2*w+1+(0+h*den p)+(a+h*growth w) ≤ 2*w+1+3*h*den p+(2*a+3*h*growth w) := by
    rw [mul_assoc 3 h,mul_assoc 3 h]
    omega
  have high := Nat.mul_le_mul_left (48*h*Fintype.card G) small
  exact (Nat.add_le_add (Nat.add_le_add (fx.volume.trans high) (fy.volume.trans high))
    back.volume).trans_eq (by ring)

theorem correct (L : Ladder G h c) (size : 2*Fintype.card G ≤ 2^w) (ok : precision w a ≤ p)
    (hf : Input a f) (hg : Input a g) : L.compute w p a f g = conv f g := by
  funext z
  rw [compute,(L.product_report size p hf hg).exact]
  exact round L (by omega : Fintype.card G ≤ 2^w) ok hf hg z

theorem limits (L : Ladder G h c) (size : 2*Fintype.card G ≤ 2^w) (p : ℕ)
    (hf : Input a f) (hg : Input a g) :
    (L.product w p a f g).slots ≤ 144*w*Fintype.card G ∧
    (L.product w p a f g).bits ≤ 144*w*Fintype.card G*capacity w a p := by
  have ht := L.height (show Fintype.card G ≤ 2^w by omega)
  have sl := Nat.mul_le_mul_right (Fintype.card G) (Nat.mul_le_mul_left 144 ht)
  have report := L.product_report size p hf hg
  refine ⟨report.slots.le.trans sl,report.volume.trans (Nat.mul_le_mul sl ?_)⟩
  unfold capacity
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)) _)

end Ladder

theorem integer_convolution (size : 2*Fintype.card G ≤ 2^w)
    (ok : precision w a ≤ p) (hf : Input a f) (hg : Input a g) :
    ∃ h c, ∃ L : Ladder G h c, h ≤ w ∧ c+1 ≤ 2*Fintype.card G ∧
      L.compute w p a f g = conv f g ∧
      (L.product w p a f g).slots ≤ 144*w*Fintype.card G ∧
      (L.product w p a f g).bits ≤ 144*w*Fintype.card G*capacity w a p := by
  obtain ⟨h,c,⟨L⟩⟩ := ladder G
  exact ⟨h,c,L,L.height (by omega),L.sizes.2,L.correct size ok hf hg,L.limits size p hf hg⟩

end ModularGame.Convolution
