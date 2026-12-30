import ModularGame.Long.ListLoss

/-!
# Marginals and loads in the joint packet experiment
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples

variable {α β G J : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
  [DecidableEq J] [Fintype J]

omit [Nonempty α] in
theorem first_avg (β : Type*) [Fintype β] [Nonempty β] (f : (J → α) → ℝ) :
    avg (fun z : J → α × β => f (fun i => (z i).1)) = avg f := by
  let e := Equiv.arrowProdEquivProdArrow J (fun _ => α) (fun _ => β)
  rw [← move e.symm (fun z => f (fun i => (z i).1)), Samples.product]
  change avg (fun v : J → α => avg (fun _ : J → β => f v)) = avg f
  simp only [constant]

omit [Nonempty β] in
theorem second_avg (α : Type*) [Fintype α] [Nonempty α] (f : (J → β) → ℝ) :
    avg (fun z : J → α × β => f (fun i => (z i).2)) = avg f := by
  let e := Equiv.arrowProdEquivProdArrow J (fun _ => α) (fun _ => β)
  rw [← move e.symm (fun z => f (fun i => (z i).2)),Samples.product]
  exact constant (α:=J → α) (avg f)

def selected (J β : Type*) (b : β) (_ : J) (v : β) := v = b

theorem identity_load (J β : Type*) [DecidableEq J] [Fintype J] [Fintype β] [Nonempty β]
    (τ : ℝ) :
    avg (fun z => flag (¬ Low (selected J β) τ z)) ≤
      Fintype.card β * Real.exp (2*(Fintype.card J/(Fintype.card β:ℝ))-τ) := by
  apply load_tail
  intro b
  simp only [selected,one,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

namespace ListWalk

variable [DecidableEq G] [Fintype G] {U : Finset G} {j r Q : ℕ}

def packets (z : BatchDraws α β U Q j r) : Draws α U Q j := fun i => (z i).2.2
def identities (z : BatchDraws α β U Q j r) : Index U Q → β := fun i => (z i).1

omit [Fintype G] [Nonempty α] in
theorem packets_avg (β : Type*) [Fintype β] [Nonempty β] (r : ℕ)
    (f : Draws α U Q j → ℝ) :
    avg (fun z : BatchDraws α β U Q j r => f (packets z)) = avg f :=
  (second_avg β (fun z : Index U Q → Fin (r+1) × Packet α j => f (fun i => (z i).2))).trans (second_avg (Fin (r+1)) f)

omit [Fintype G] [Nonempty β] in
theorem identities_avg (α : Type*) [Fintype α] [Nonempty α] (j r : ℕ)
    (f : (Index U Q → β) → ℝ) :
    avg (fun z : BatchDraws α β U Q j r => f (identities z)) = avg f :=
  first_avg (Fin (r+1) × Packet α j) f

end ListWalk
end ModularGame.Long
