import ModularGame.Convolution.Fold
import ModularGame.Convolution.Column
import ModularGame.Convolution.Integer

/-!
# Cell convolution by padding and folding

The digit range is embedded injectively only on the input cell.
The output table may have duplicate keys. We keep all rows and
sum the coefficients for equal keys, which also handles wrapped
sums in a nonsplit extension.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

def Cell (f : K →+ G) (g v : G) (k : ℕ) : Set G :=
  {x | ∃ i < k, ∃ z, v+i • g+f z=x}

def NoRepeat (f : K →+ G) (g : G) (k : ℕ) :=
  Function.Injective (fun p : Fin k × K => p.1.val • g + f p.2)

variable {k : ℕ} [NeZero k] {f : K →+ G} {g v : G} {x y : G → ℤ}

def key (f : K →+ G) (g v : G) (u : ZMod (2*k) × K) := v+u.1.val • g+f u.2

def pad (k : ℕ) (f : K →+ G) (g v : G) (x : G → ℤ) (u : ZMod (2*k) × K) :=
  if u.1.val<k then x (key f g v u) else 0

def Supported (x : G → ℤ) (S : Set G) := ∀ z, x z ≠ 0 → z ∈ S

omit [NeZero k] in
theorem active {u : ZMod (2*k) × K} (nz : pad k f g v x u ≠ 0) : u.1.val < k := by
  by_contra large
  simp [pad,large] at nz

omit [NeZero k] in
theorem pad_input {a : ℕ} (f : K →+ G) (g v : G) (k : ℕ) (hx : Input a x) :
    Input a (pad k f g v x) := by
  intro u
  rw [pad]
  split
  · exact hx _
  simp

theorem key_inj (inj : NoRepeat f g k) {u t : ZMod (2*k) × K}
    (hu : u.1.val < k) (ht : t.1.val < k)
    (eq : key f g v u = key f g v t) : u=t := by
  unfold key at eq
  rw [add_assoc,add_assoc] at eq
  have same := inj (a₁:=(⟨u.1.val,hu⟩,u.2)) (a₂:=(⟨t.1.val,ht⟩,t.2)) (add_left_cancel eq)
  exact Prod.ext (ZMod.val_injective _ (congrArg (fun p => p.1.val) same))
    (congrArg (fun p : Fin k × K => p.2) same)

omit [NeZero k] in
theorem sums {u t : ZMod (2*k) × K} (hx : pad k f g v x u ≠ 0)
    (hy : pad k f g v y t ≠ 0) :
    key f g (v+v) (u+t) = key f g v u + key f g v t := by
  have low : u.1.val+t.1.val<2*k := by have := active hx; have := active hy; omega
  simp only [key,Prod.fst_add,Prod.snd_add,ZMod.val_add_of_lt low,add_smul,map_add]
  abel

variable [Fintype K] [DecidableEq G]

theorem unpad (inj : NoRepeat f g k) (support : Supported x (Cell f g v k)) :
    fold (key f g v) (pad k f g v x) = x := by
  funext z
  unfold fold
  by_cases zero : x z=0
  · rw [zero]
    exact sum_eq_zero fun u _ => by
      by_cases eq : key f g v u=z <;> simp [eq,pad,zero]
  obtain ⟨i,hi,t,eq⟩ := support z zero
  let u : ZMod (2*k) × K := (i,t)
  have dig : u.1.val=i := ZMod.val_natCast_of_lt (by omega)
  have hu : u.1.val<k := by omega
  have keyeq : key f g v u=z := by unfold key; rw [dig]; exact eq
  rw [Fintype.sum_eq_single u]
  · simp [pad,keyeq,hu]
  intro w ne
  by_cases hit : key f g v w=z
  · have far : ¬ w.1.val<k := fun hw => ne (key_inj inj hw hu (hit.trans keyeq.symm))
    simp [pad,far]
  simp [hit]

variable [Fintype G]

theorem pad_fold (inj : NoRepeat f g k) (sx : Supported x (Cell f g v k))
    (sy : Supported y (Cell f g v k)) :
    fold (key f g (v+v)) (conv (pad k f g v x) (pad k f g v y)) = conv x y := by
  rw [folded_convolution (key f g v) (key f g v) _ _ _ (fun _ _ => sums),
    unpad inj sx,unpad inj sy]

theorem cell_convolution {h c w p a : ℕ} (L : Ladder K h c) (inj : NoRepeat f g k)
    (size : 4*(k*Fintype.card K) ≤ 2^w) (ok : precision w a ≤ p)
    (sx : Supported x (Cell f g v k)) (sy : Supported y (Cell f g v k))
    (hx : Input a x) (hy : Input a y) :
    let A := L.column k
    let X := pad k f g v x
    let Y := pad k f g v y
    Fintype.card (ZMod (2*k) × K) = 2*(k*Fintype.card K) ∧
    fold (key f g (v+v)) (A.compute w p a X Y) = conv x y ∧
    (A.product w p a X Y).slots ≤ 288*w*(k*Fintype.card K) ∧
    (A.product w p a X Y).bits ≤ 288*w*(k*Fintype.card K)*capacity w a p := by
  intro A X Y
  have ample : 2*Fintype.card (ZMod (2*k) × K) ≤ 2^w := by rw [column_size]; omega
  have px : Input a X := pad_input f g v k hx
  have py : Input a Y := pad_input f g v k hy
  obtain ⟨slots,bits⟩ := A.limits ample p px py
  refine ⟨column_size _ _,?_,?_,?_⟩
  · rw [A.correct ample ok px py]
    exact pad_fold inj sx sy
  · exact slots.trans_eq (by rw [column_size]; ring)
  exact bits.trans_eq (by rw [column_size]; ring)

end ModularGame.Convolution
