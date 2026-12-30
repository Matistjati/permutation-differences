import ModularGame.Convolution.Transform

/-!
# A charged dyadic circuit for a single digit block

A job records its values, the total digit slots of the sixteen
packed products per block, and their allocated bit lengths. The
products are formed once for the block, before reading its rows.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

structure Job (X : Type*) where
  value : X → ℂ
  slots : ℕ
  bits : ℕ

structure Report {X : Type*} (q a w : ℕ) (s : ℕ) (f : X → ℂ) (J : Job X) : Prop where
  exact : ∀ i, J.value i = f i
  box : ∀ i, Box q a (J.value i)
  slots : J.slots = s
  volume : J.bits ≤ s * (2*w+1+q+a)

variable {d w p q a : ℕ}

def den (p : ℕ) := 3*(p+2)
def growth (w : ℕ) := w+3

namespace Block

def preBits (p q a : ℕ) := ((p+2)+q)+(1+a)
def midBits (p : ℕ) := (p+2)+1
def channel (w p q a : ℕ) := width w (preBits p q a) (midBits p)

def work (A : Block d) (w p q a : ℕ) (x : Fin d → ℂ) : Job (Fin d) :=
  let T := products w ((p+2)+q) (p+2) (1+a) 1 (fun j => A.pre j*x j) A.mid
  let R := radix w (preBits p q a) (midBits p)
  { value := fun t => A.post t * readTable R ((p+2)+q+(p+2)) T (d+t.val)
    slots := 16*(d+2*d)
    bits := 16*(d+2*d) * channel w p q a }

variable {A : Block d} {x : Fin d → ℂ}

theorem work_eq (size : 2*d ≤ 2^w) (h : Prepared p A) (hx : ∀ j, Box q a (x j))
    (t : Fin d) : (A.work w p q a x).value t = ∑ j, A.entry t j * x j := by
  rw [apply_eq]
  exact congrArg (fun z => A.post t*z)
    (packed_exact (show d ≤ 2^w by omega) size (fun j => (h.pre j).mul (hx j)) h.mid
      (show d+t.val < d+2*d by omega))

theorem work_valid (size : 2*d ≤ 2^w) (h : Prepared p A) (hx : ∀ j, Box q a (x j)) :
    Report (q+den p) (a+growth w) w (48*d)
      (fun t => ∑ j, A.entry t j * x j) (A.work w p q a x) := by
  refine ⟨work_eq size h hx,?_,by change 16*(d+2*d)=_; omega,?_⟩
  · intro t
    rw [work_eq size h hx,show q+den p = ((p+2)+((p+2)+(p+2)))+q by unfold den; omega,
      show a+growth w = (1+(1+1)+a)+w by unfold growth; omega]
    apply box_sum
    · rw [Fintype.card_fin]; omega
    exact fun j => ((h.post t).mul ((h.pre j).mul (h.mid (ix t j)))).mul (hx j)
  change 16*(d+2*d)*channel w p q a ≤ _
  rw [show 16*(d+2*d) = 48*d by omega]
  exact Nat.mul_le_mul_left _ (by unfold channel width preBits midBits den growth; omega)

theorem allocated (size : 2*d ≤ 2^w) (h : Prepared p A) (hx : ∀ j, Box q a (x j))
    (i j s t : Bool) :
    products w ((p+2)+q) (p+2) (1+a) 1 (fun j => A.pre j*x j) A.mid i j s t <
      2^(channel w p q a * (d+2*d)) ∧ channel w p q a ≤ 2*w+1+(q+den p)+(a+growth w) := by
  have _inputSize : d ≤ 2^w := by omega
  exact ⟨packed_size w (fun v => (h.pre v).mul (hx v)) h.mid i j s t,
    by unfold channel width preBits midBits den growth; omega⟩

end Block
end ModularGame.Convolution
