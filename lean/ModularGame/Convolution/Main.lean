import ModularGame.Convolution.Cells
import ModularGame.Convolution.Preparation
import ModularGame.Convolution.Rounding

/-!
# Exact group convolution at the scales of the paper

The size parameter w is any positive integer with 4n ≤ 2^w.
Polynomially bounded input and a quadratic precision in w suffice.
The theorem bounds the chain tables, character preparation, packed
multiplication slots and total packed bit volume, and proves that
reading the last words by integer division returns the convolution.
No machine model for integer multiplication is assumed.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {h c w p n a A : ℕ} {f g : G → ℤ}

structure Exact (L : Ladder G h c) (w p a : ℕ) (f g : G → ℤ) : Prop where
  height : h ≤ w
  chain : c+1 ≤ 2*Fintype.card G
  roots : L.roots ≤ 8*Fintype.card G
  init : L.codes.build ≤ 2*w*Fintype.card G
  space : L.codes.space ≤ 2*Fintype.card G
  slots : (L.product w p a f g).slots ≤ 144*w*Fintype.card G
  volume : (L.product w p a f g).bits ≤ 144*w*Fintype.card G*capacity w a p
  correct : L.compute w p a f g = conv f g
  integer : ∀ z, roundedWord (Fintype.card G) (3*h*den p)
    ((L.product w p a f g).value z)=conv f g z
  finalBits : ∀ z, |2*word (3*h*den p) true ((L.product w p a f g).value z) +
    (2:ℤ)^(3*h*den p)| ≤ 2^(3*h*den p+(2*a+3*h*growth w)+2)

theorem exact_at (L : Ladder G h c) (size : 2*Fintype.card G ≤ 2^w)
    (ok : precision w a ≤ p) (hf : Input a f) (hg : Input a g) :
    Exact L w p a f g := by
  have low : Fintype.card G ≤ 2^w := by omega
  obtain ⟨roots,init,space⟩ := L.preparation low
  obtain ⟨slots,bits⟩ := L.limits size p hf hg
  exact ⟨L.height low,L.sizes.2,roots,init,space,slots,bits,L.correct size ok hf hg,
    L.integer_result size ok hf hg,fun z => ((L.product_report size p hf hg).box z).numerator⟩

theorem precision_square (A : ℕ) (wp : 0 < w) :
    precision w (w*A) ≤ (2*A+14)*w^2 := by
  have large := Nat.le_mul_of_pos_right w wp
  have use := Nat.mul_le_mul_left A large
  unfold precision
  linarith only [wp,large,use]

theorem exact_convolution (order : Fintype.card G ≤ 2*n) (size : 4*n ≤ 2^w)
    (hf : ∀ x, (f x).natAbs ≤ n^A) (hg : ∀ x, (g x).natAbs ≤ n^A) :
    ∃ h c, ∃ L : Ladder G h c, Exact L w ((2*A+14)*w^2) (w*A) f g := by
  obtain ⟨h,c,⟨L⟩⟩ := ladder G
  have wp : 0 < w := by
    have := (show 0 < Fintype.card G from Fintype.card_pos)
    by_contra! h
    rw [show w=0 by omega,pow_zero] at size
    omega
  have bound : n^A ≤ 2^(w*A) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  exact ⟨h,c,L,exact_at L (by omega) (precision_square _ wp)
    (fun x => (hf x).trans bound) (fun x => (hg x).trans bound)⟩

end ModularGame.Convolution
