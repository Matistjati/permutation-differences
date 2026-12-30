import ModularGame.Counting.Assignments
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Monomials in the permanent of the Cayley table

The coefficient is taken in a polynomial ring with one commuting
indeterminate per group element. The exponents are exactly the
frequencies of the indexed input.
-/
open Finset MvPolynomial
noncomputable section
namespace ModularGame.Counting

variable {I K G : Type*} [Fintype I] [Fintype K] [DecidableEq G]
  {x : I → G} {y : K → G}

def exponent (x : I → G) : G →₀ ℕ := ∑ i, Finsupp.single (x i) 1

theorem exponent_apply (x : I → G) (v : G) : exponent x v = freq univ x v := by
  rw [exponent,Finsupp.finsetSum_apply,freq,card_filter]
  exact sum_congr rfl fun i _ => Finsupp.single_apply

theorem exponent_eq : exponent x = exponent y ↔ ∀ v, freq univ x v = freq univ y v := by
  simp only [← exponent_apply,Finsupp.ext_iff]

omit [DecidableEq G] in
theorem term (x : I → G) : (∏ i, X (x i) : MvPolynomial G ℕ) = monomial (exponent x) 1 :=
  (monomial_sum_one univ (fun i => Finsupp.single (x i) 1)).symm

variable [Add G]

def labels (σ : Equiv.Perm G) (u : G) := σ u + u

def cayley (G : Type*) [Add G] : Matrix G G (MvPolynomial G ℕ) :=
  fun u v => X (u+v)

variable [Fintype G]

abbrev Contributor (x : I → G) :=
  {σ : Equiv.Perm G // exponent (labels σ) = exponent x}

theorem expand (G : Type*) [DecidableEq G] [Fintype G] [Add G] :
    (cayley G).permanent = ∑ σ : Equiv.Perm G, monomial (exponent (labels σ)) 1 := by
  exact sum_congr rfl fun σ _ => term (labels σ)

theorem coefficient (x : I → G) :
    (cayley G).permanent.coeff (exponent x) = Nat.card (Contributor x) := by
  rw [expand,coeff_sum,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  exact sum_congr rfl fun σ _ => coeff_monomial _ _ _

end ModularGame.Counting
