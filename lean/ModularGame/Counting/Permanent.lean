import ModularGame.Counting.Polynomial

/-!
# Ordered witnesses and coefficients of the Cayley permanent

The second coordinate of a witness indexes the columns. For a fixed
contributing matrix permutation, the assignments of occurrences to
the selected entries give exactly the product of factorials.
-/
open Finset
noncomputable section
namespace ModularGame.Counting

variable {I G : Type*} [Fintype I] [DecidableEq G] [Fintype G] [AddCommGroup G]
  {x : I → G}

def row (p : Witness x) : Equiv.Perm G := p.val.2.symm.trans p.val.1

def columns (p : Witness x) : Assignment x (labels (row p)) :=
  ⟨p.val.2,fun i => by simp [labels,row,p.property i]⟩

theorem contributes (p : Witness x) : exponent (labels (row p)) = exponent x :=
  exponent_eq.mpr (fun v => (same_counts (columns p) v).symm)

omit [DecidableEq G] in
theorem descriptor_ext {a b : Σ σ : Contributor x, Assignment x (labels σ.val)}
    (pr : a.1.val = b.1.val) (col : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨σ,u⟩
  rcases b with ⟨τ,v⟩
  have eq : σ = τ := Subtype.ext pr
  subst τ
  exact congrArg (Sigma.mk σ) (Subtype.ext col)

def decompose (x : I → G) :
    Witness x ≃ (Σ σ : Contributor x, Assignment x (labels σ.val)) where
  toFun p := ⟨⟨row p,contributes p⟩,columns p⟩
  invFun t := ⟨(t.2.val.trans t.1.val,t.2.val),fun i => (t.2.property i).symm⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Equiv.ext fun i => by simp [columns,row]
    rfl
  right_inv t := by
    rcases t with ⟨⟨σ,h⟩,⟨b,hb⟩⟩
    have eq : row (x:=x) ⟨(b.trans σ,b),fun i => (hb i).symm⟩ = σ := by
      exact Equiv.ext fun i => by simp [row]
    exact descriptor_ext eq rfl

theorem permanent_identity (x : I → G) :
    Nat.card (Witness x) =
      (cayley G).permanent.coeff (exponent x) * ∏ v, (freq univ x v).factorial := by
  classical
  rw [Nat.card_congr (decompose x),Nat.card_sigma,coefficient,Nat.card_eq_fintype_card]
  rw [← smul_eq_mul,← card_univ,← sum_const]
  exact sum_congr rfl fun σ _ => assignments (exponent_eq.mp σ.property.symm)

theorem permanent_lower (size : Fintype.card I = Fintype.card G)
    (two : 1 < Fintype.card G) (zero : ∑ i, x i = 0) :
    (Fintype.card G).factorial * (Fintype.card G-1).factorial ≤
      (cayley G).permanent.coeff (exponent x) *
        (∏ v, (freq univ x v).factorial) * (Fintype.card G-1)^(Fintype.card G-1) := by
  rw [← permanent_identity]
  exact witness_count size two x zero

theorem occurs_iff (size : Fintype.card I = Fintype.card G) (x : I → G) :
    0 < (cayley G).permanent.coeff (exponent x) ↔ ∑ i, x i = 0 := by
  classical
  have pos : 0 < ∏ v, (freq univ x v).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  rw [← Nat.mul_pos_iff_of_pos_right pos,← permanent_identity,Nat.card_eq_fintype_card,
    Fintype.card_pos_iff,← hall size x]
  exact ⟨fun ⟨p⟩ => ⟨p.val.1,p.val.2,p.property⟩,fun ⟨a,b,h⟩ => ⟨⟨(a,b),h⟩⟩⟩

end ModularGame.Counting
