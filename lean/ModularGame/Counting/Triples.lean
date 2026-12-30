import ModularGame.Counting.Permanent

/-!
# Distinct inputs and additive triples of permutations
-/
open Finset
noncomputable section
namespace ModularGame.Counting

variable {I G : Type*} [AddCommGroup G]

abbrev Triple (G : Type*) [AddCommGroup G] :=
  Σ x : Equiv.Perm G, Witness (fun i => x i)

def normalize (x : I ≃ G) : Witness (fun i => x i) ≃ Witness (id : G → G) where
  toFun p := ⟨(x.symm.trans p.val.1,x.symm.trans p.val.2),fun i =>
    (x.apply_symm_apply i).symm.trans (p.property (x.symm i))⟩
  invFun p := ⟨(x.trans p.val.1,x.trans p.val.2),fun i => p.property (x i)⟩
  left_inv p := by
    exact Subtype.ext (Prod.ext (Equiv.ext fun i => by simp) (Equiv.ext fun i => by simp))
  right_inv p := by
    exact Subtype.ext (Prod.ext (Equiv.ext fun i => by simp) (Equiv.ext fun i => by simp))

variable [Fintype G]

theorem triples (x : I ≃ G) :
    Nat.card (Triple G) = (Fintype.card G).factorial*Nat.card (Witness (fun i => x i)) := by
  classical
  rw [Nat.card_congr (normalize x),← Fintype.card_perm,← card_univ,← smul_eq_mul,← sum_const]
  unfold Triple
  rw [Nat.card_sigma]
  exact sum_congr rfl fun σ _ => Nat.card_congr (normalize σ)

variable [Fintype I] [DecidableEq G]

theorem distinct_coeff (x : I ≃ G) :
    Nat.card (Witness (fun i => x i)) = (cayley G).permanent.coeff (exponent (fun i => x i)) := by
  have one (v : G) : freq univ (fun i => x i) v = 1 := by
    classical
    apply card_eq_one.mpr
    refine ⟨x.symm v,?_⟩
    ext i
    simp [Equiv.eq_symm_apply]
  rw [permanent_identity]
  simp [one]

end ModularGame.Counting
