import ModularGame.Counting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Mean number of ordered witnesses

The index type need not be the group. A list of total zero is
specified freely away from one index. A list equipped with an
ordered witness is specified by the pair of permutations.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Counting

abbrev ZeroList (I G : Type*) [Fintype I] [AddCommGroup G] :=
  {x : I → G // ∑ i, x i = 0}

abbrev Witness {I G : Type*} [Add G] (x : I → G) :=
  {p : (I ≃ G) × (I ≃ G) // ∀ i, x i = p.1 i + p.2 i}

variable {I G : Type*} [Fintype I] [AddCommGroup G]

section
variable [DecidableEq I]

def fill (i : I) (y : ↥(univ.erase i) → G) (j : I) :=
  if h : j ∈ univ.erase i then y ⟨j,h⟩ else -∑ a, y a

theorem fill_rest (i : I) (y : ↥(univ.erase i) → G) (j : ↥(univ.erase i)) :
    fill i y j.val = y j := by simp [fill,j.property]

theorem fill_sum (i : I) (y : ↥(univ.erase i) → G) : ∑ j, fill i y j = 0 := by
  rw [← add_sum_erase _ _ (mem_univ i),← sum_coe_sort]
  simp only [fill_rest]
  simp [fill]

def omitOne (i : I) : ZeroList I G ≃ (↥(univ.erase i) → G) where
  toFun x j := x.val j.val
  invFun y := ⟨fill i y,fill_sum i y⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases h : j=i
    · subst j
      have total := x.property
      rw [← add_sum_erase _ _ (mem_univ i),← sum_coe_sort] at total
      simp only [fill,notMem_erase,dite_false]
      exact (eq_neg_of_add_eq_zero_left total).symm
    exact fill_rest i (fun j => x.val j.val) ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  right_inv y := funext (fill_rest i y)

end

variable [Fintype G]

theorem zero_count (size : Fintype.card I = Fintype.card G) :
    Nat.card (ZeroList I G) = Fintype.card G^(Fintype.card G-1) := by
  classical
  have pos : 0 < Fintype.card I := by rw [size]; exact Fintype.card_pos
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  rw [Nat.card_congr (omitOne (G:=G) i),Nat.card_fun,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,size]

def collect (size : Fintype.card I = Fintype.card G) :
    (Σ x : ZeroList I G, Witness x.val) ≃ ((I ≃ G) × (I ≃ G)) where
  toFun s := s.2.val
  invFun p :=
    ⟨⟨fun i => p.1 i + p.2 i,(hall size _).mp ⟨p.1,p.2,fun _ => rfl⟩⟩,⟨p,fun _ => rfl⟩⟩
  left_inv s := by
    rcases s with ⟨⟨x,h⟩,⟨p,hp⟩⟩
    have eq : x = fun i => p.1 i+p.2 i := funext hp
    subst x
    rfl
  right_inv _ := rfl

theorem total_witnesses (size : Fintype.card I = Fintype.card G) :
    (∑ x : ZeroList I G, Nat.card (Witness x.val)) = (Fintype.card G).factorial^2 := by
  classical
  have cnt : Nat.card (I ≃ G) = (Fintype.card G).factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_equiv (Fintype.equivOfCardEq size),size]
  rw [← Nat.card_sigma,Nat.card_congr (collect size),Nat.card_prod,cnt,sq]

def mean (n : ℕ) := (n.factorial:ℝ)^2 / (n:ℝ)^(n-1)
def lower (n : ℕ) := (n.factorial:ℝ)*(n-1).factorial / ((n:ℝ)-1)^(n-1)

theorem mean_count (size : Fintype.card I = Fintype.card G) :
    (∑ x : ZeroList I G, (Nat.card (Witness x.val):ℝ)) / Nat.card (ZeroList I G) =
      mean (Fintype.card G) := by
  rw [← Nat.cast_sum,total_witnesses size,zero_count size,mean]
  push_cast
  rfl

end ModularGame.Counting
