import ModularGame.Convolution.Characters
import ModularGame.Convolution.Kernel

/-!
# Bluestein blocks, including the twist of the incoming digit

A d by d block needs d input scalars, d output scalars and a
kernel of length 2d. Its conjugate transpose has the same form.
All the exact scalars can use denominator 2d times the old group
order in their angles.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Convolution

structure Block (d : ℕ) where
  pre : Fin d → ℂ
  mid : Fin (2*d) → ℂ
  post : Fin d → ℂ

variable {d m : ℕ}

def ix (t j : Fin d) : Fin (2*d) := ⟨d+t.val-j.val,by omega⟩

namespace Block

def entry (A : Block d) (t j : Fin d) := A.post t * (A.pre j * A.mid (ix t j))

def rev (A : Block d) : Block d where
  pre j := conj (A.post j)
  post t := conj (A.pre t)
  mid k := conj (A.mid (if h : 0 < k.val then ⟨2*d-k.val,by omega⟩ else k))

theorem reverse (A : Block d) (t j : Fin d) :
    A.rev.entry t j = conj (A.entry j t) := by
  have pos : 0 < (ix t j).val := by unfold ix; simp only; omega
  have eq : (if h : 0 < (ix t j).val then (⟨2*d-(ix t j).val,by omega⟩ : Fin (2*d))
      else ix t j) = ix j t := by
    rw [dite_eq_left pos]
    apply Fin.ext
    unfold ix; simp only; omega
  simp only [entry,rev,eq,map_mul]
  ring

theorem apply_eq (A : Block d) (x : Fin d → ℂ) (t : Fin d) :
    (∑ j, A.entry t j * x j) =
      A.post t * lin (fun j => A.pre j*x j) A.mid (d+t.val) := by
  unfold lin
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have one (k : Fin (2*d)) : (j.val+k.val=d+t.val) ↔ ix t j=k := by
    rw [Fin.ext_iff]
    unfold ix; simp only; omega
  simp only [one,sum_ite_eq,mem_univ,ite_true,entry]
  ring
end Block

def gap (d k : ℕ) := (k-d)^2+(d-k)^2

theorem gap_identity (t j : Fin d) :
    t.val^2+j.val^2 = 2*(t.val*j.val)+gap d (ix t j).val := by
  let k := (ix t j).val
  have eq : (k:ℤ)+j.val=d+(t.val:ℤ) := by unfold k ix; simp only; omega
  have gap_eq : (gap d k:ℤ) = ((t.val:ℤ)-j.val)^2 := by
    unfold gap
    rcases le_total d k with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h,
        show (k:ℤ)-d=t.val-(j.val:ℤ) by omega]
      norm_num
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h,
      show (d:ℤ)-k= -((t.val:ℤ)-j.val) by omega]
    norm_num
    ring
  have id : (t.val:ℤ)^2+j.val^2=2*((t.val:ℤ)*j.val)+gap d k := by rw [gap_eq]; ring
  exact_mod_cast id

def chirp (d : ℕ) (k : ℕ) := ω (2*d)^(k^2)

def bluestein (d : ℕ) (z : ℂ) : Block d where
  pre j := z^j.val * chirp d j.val
  post t := chirp d t.val
  mid k := (ω (2*d) ^ gap d k.val)⁻¹

theorem bluestein_entry (z : ℂ) (t j : Fin d) :
    (bluestein d z).entry t j=(z*ω d^t.val)^j.val := by
  simp only [Block.entry,bluestein,chirp]
  have id := congrArg (fun u : ℕ => ω (2*d)^u) (gap_identity t j)
  simp only [pow_add] at id
  rw [pow_mul,ω_left (by decide : 0 < 2),pow_mul] at id
  have ne := pow_ne_zero (gap d (ix t j).val) (ω_ne (2*d))
  rw [mul_pow]
  calc
    _ = z^j.val * ((ω (2*d)^(t.val^2) * ω (2*d)^(j.val^2)) *
        (ω (2*d)^gap d (ix t j).val)⁻¹) := by ring
    _ = _ := by rw [id,mul_inv_cancel_right₀ ne]

namespace Step
variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [Fintype K] (E : Step G K d)

theorem pre_angle (χ : Dual K) (j : Fin d) :
    (bluestein d (E.twist χ)).pre j =
      ω (2*(d*Fintype.card K)) ^ (2*E.twistCode χ*j.val+Fintype.card K*j.val^2) := by
  rw [pow_add,pow_mul,pow_mul,ω_left (by decide : 0 < 2)]
  simp only [bluestein,twist,chirp]
  have h : ω (2*(d*Fintype.card K))^Fintype.card K = ω (2*d) := by
    rw [← Nat.mul_assoc,ω_right Fintype.card_pos]
  rw [pow_mul _ (Fintype.card K),h]

theorem row_block [Fintype G] (χ : Dual K) (t j : Fin d) (x : K) :
    E.rows (χ,t) (E.table (j,x))=(bluestein d (E.twist χ)).entry t j*χ x := by
  rw [E.factor,bluestein_entry]
end Step

end ModularGame.Convolution
