import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Erdős–Turán construction

The digits of the integer attached to i record i and its square modulo p.
The proof uses the initial a residues, starting at zero.
-/
open Finset Function
noncomputable section
namespace ModularGame.Lower

def UniqueSums {A : Type*} [Add A] (U : Finset A) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a+b=c+d → a=c ∨ a=d

namespace Sidon
variable {p : ℕ} [NeZero p]

def code (i : ZMod p) := 2*p*i.val + (i*i).val

theorem code_lt (i : ZMod p) : code i < 2*p^2 := by
  have b := ZMod.val_lt (i*i)
  have a := Nat.mul_le_mul_left (2*p) (ZMod.val_lt i)
  unfold code
  nlinarith

theorem code_div (i : ZMod p) : code i / (2*p) = i.val := by
  have hp := NeZero.pos p
  have b := ZMod.val_lt (i*i)
  rw [code,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]

theorem sum_div (i j : ZMod p) : (code i+code j)/(2*p) = i.val+j.val := by
  have hp := NeZero.pos p
  have a := ZMod.val_lt (i*i)
  have b := ZMod.val_lt (j*j)
  rw [show code i+code j = 2*p*(i.val+j.val) + ((i*i).val+(j*j).val) by unfold code; ring,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]

theorem cast_code (i : ZMod p) : (code i : ZMod p) = i^2 := by
  simp [code,pow_two]

theorem code_unique [Fact p.Prime] (big : 2 < p)
    (a b c d : ZMod p) (e : code a + code b = code c + code d) : a=c ∨ a=d := by
  have s : a+b=c+d := by
    have h := congrArg (fun z : ℕ => z/(2*p)) e
    rw [sum_div,sum_div] at h
    simpa using congrArg (fun z : ℕ => (z : ZMod p)) h
  have q : a^2+b^2=c^2+d^2 := by
    simpa only [Nat.cast_add,cast_code] using congrArg (fun z : ℕ => (z : ZMod p)) e
  have two : (2 : ZMod p) ≠ 0 := by
    have e2 := ZMod.val_natCast_of_lt big
    norm_num at e2
    exact fun e => by rw [e,ZMod.val_zero] at e2; omega
  have eq : 2*((a-c)*(a-d))=0 := by
    rw [show b = c+d-a by rw [← s]; abel] at q
    linear_combination q
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left two)).imp sub_eq_zero.mp sub_eq_zero.mp

end Sidon

theorem uniqueSums_exists {P a p : ℕ} [NeZero P]
    (hp : p.Prime) (big : 2 < p) (size : a ≤ p) (room : 4*p^2 ≤ P) :
    ∃ U : Finset (ZMod P), U.card = a ∧ UniqueSums U := by
  let _ : Fact p.Prime := ⟨hp⟩
  let g (i : Fin a) := (i.val : ZMod p)
  let f (i : Fin a) := (Sidon.code (g i) : ZMod P)
  have val (i : Fin a) : (f i).val = Sidon.code (g i) :=
    ZMod.val_natCast_of_lt ((Sidon.code_lt _).trans_le (by omega))
  have gv (i : Fin a) : (g i).val = i.val := ZMod.val_natCast_of_lt (i.isLt.trans_le size)
  have inj : Injective f := by
    intro i j e
    have h : Sidon.code (g i) = Sidon.code (g j) := by rw [← val, ← val,e]
    apply Fin.ext
    rw [← gv,← gv, ← Sidon.code_div, ← Sidon.code_div (g j),h]
  refine ⟨univ.image f, by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  intro u hu v hv w hw z hz e
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  obtain ⟨k,_,rfl⟩ := mem_image.mp hw
  obtain ⟨l,_,rfl⟩ := mem_image.mp hz
  have sv (i j : Fin a) : (f i + f j).val = Sidon.code (g i) + Sidon.code (g j) := by
    unfold f
    rw [← Nat.cast_add]
    apply ZMod.val_natCast_of_lt
    have h₁ := Sidon.code_lt (g i)
    have h₂ := Sidon.code_lt (g j)
    omega
  have ee : Sidon.code (g i) + Sidon.code (g j) = Sidon.code (g k) + Sidon.code (g l) :=
    by rw [← sv,← sv,e]
  rcases Sidon.code_unique big _ _ _ _ ee with h|h
  · left; unfold f; rw [h]
  · right; unfold f; rw [h]

end ModularGame.Lower
