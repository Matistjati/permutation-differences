import ModularGame.Convolution.Cells
import Mathlib.Data.Set.Card

/-!
# Cardinality and operations on translated cells

These lemmas use the very same Cell and NoRepeat as the convolution.
Sumsets may wrap or have repeated representatives after addition.
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]
  {f : K →+ G} {g v w : G} {k l : ℕ}

theorem cell_image (f : K →+ G) (g v : G) (k : ℕ) :
    Cell f g v k = (fun p : Fin k × K => v+(p.1.val • g+f p.2)) '' Set.univ := by
  ext x
  constructor
  · rintro ⟨i,hi,z,rfl⟩
    exact ⟨(⟨i,hi⟩,z),Set.mem_univ _,(add_assoc _ _ _).symm⟩
  rintro ⟨⟨i,z⟩,_,rfl⟩
  exact ⟨i.val,i.isLt,z,add_assoc _ _ _⟩

theorem cell_size [Fintype K] (inj : NoRepeat f g k) (v : G) :
    (Cell f g v k).ncard = k * Fintype.card K := by
  have faithful : Function.Injective (fun p : Fin k × K => v+(p.1.val • g+f p.2)) :=
    fun _ _ e => inj (add_left_cancel e)
  rw [cell_image,Set.ncard_image_of_injective _ faithful,Set.ncard_univ,Nat.card_prod,
    Nat.card_fin,Nat.card_eq_fintype_card]

theorem cell_bound [Fintype K] (f : K →+ G) (g v : G) (k : ℕ) :
    (Cell f g v k).ncard ≤ k * Fintype.card K := by
  rw [cell_image]
  refine le_trans (Set.ncard_image_le (Set.finite_univ)) ?_
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card]

theorem add_cell (kp : 0 < k) (lp : 0 < l) :
    Set.image2 (·+·) (Cell f g v k) (Cell f g w l) =
      Cell f g (v+w) (k+l-1) := by
  ext x
  constructor
  · rintro ⟨_,⟨i,hi,z,rfl⟩,_,⟨j,hj,t,rfl⟩,rfl⟩
    refine ⟨i+j,by omega,z+t,?_⟩
    rw [add_smul,map_add]
    abel_nf
  rintro ⟨i,hi,z,rfl⟩
  let a := min i (k-1)
  have cut : a+(i-a)=i := by unfold a; omega
  refine ⟨_,⟨a,by unfold a; omega,z,rfl⟩,_,⟨i-a,by unfold a; omega,0,rfl⟩,?_⟩
  have sm : a • g+(i-a) • g = i • g := by rw [← add_smul,cut]
  rw [map_zero,← sm]
  abel_nf

theorem translate_cell (f : K →+ G) (g v w : G) (k : ℕ) :
    (fun x => w+x) '' Cell f g v k = Cell f g (w+v) k := by
  ext x
  constructor
  · rintro ⟨_,⟨i,hi,z,rfl⟩,rfl⟩
    exact ⟨i,hi,z,by abel_nf⟩
  rintro ⟨i,hi,z,rfl⟩
  exact ⟨_,⟨i,hi,z,rfl⟩,by abel_nf⟩

theorem reflect_cell (f : K →+ G) (g v w : G) (k : ℕ) :
    (fun x => w-x) '' Cell f g v k = Cell f g (w-v-(k-1) • g) k := by
  have split {i : ℕ} (hi : i < k) : (k-1) • g = (k-1-i) • g+i • g := by
    rw [← add_smul,Nat.sub_add_cancel (by omega)]
  ext x
  constructor
  · rintro ⟨_,⟨i,hi,z,rfl⟩,rfl⟩
    refine ⟨k-1-i,by omega,-z,?_⟩
    rw [split hi,map_neg]
    abel_nf
  rintro ⟨i,hi,z,rfl⟩
  refine ⟨_,⟨k-1-i,by omega,-z,rfl⟩,?_⟩
  rw [split hi,map_neg]
  abel_nf

theorem same_cell (f : K →+ G) (g v : G) (t : K) (k : ℕ) :
    Cell f g (v+f t) k = Cell f g v k := by
  ext x
  constructor
  · rintro ⟨i,hi,z,rfl⟩
    exact ⟨i,hi,t+z,by rw [map_add]; abel_nf⟩
  rintro ⟨i,hi,z,rfl⟩
  exact ⟨i,hi,z-t,by rw [map_sub]; abel_nf⟩

theorem join_cell (f : K →+ G) (g v : G) (a b : ℕ) :
    Cell f g v (a+b) = Cell f g v a ∪ Cell f g (v+a • g) b := by
  ext x
  constructor
  · rintro ⟨i,hi,z,rfl⟩
    by_cases small : i < a
    · exact Or.inl ⟨i,small,z,rfl⟩
    refine Or.inr ⟨i-a,by omega,z,?_⟩
    rw [add_assoc v,← add_smul,Nat.add_sub_of_le (by omega)]
  rintro (⟨i,hi,z,rfl⟩|⟨j,hj,t,rfl⟩)
  · exact ⟨i,by omega,z,rfl⟩
  exact ⟨a+j,by omega,t,by rw [add_smul]; abel_nf⟩

theorem cell_mono (f : K →+ G) (g v : G) (le : k ≤ l) :
    Cell f g v k ⊆ Cell f g v l :=
  fun _ ⟨i,hi,z,e⟩ => ⟨i,hi.trans_le le,z,e⟩

theorem saturate {d : ℕ} {t : K} (dp : 0 < d) (carry : d • g = f t) (v : G) (k : ℕ) :
    Cell f g v k = Cell f g v (min k d) := by
  refine Set.Subset.antisymm ?_ (cell_mono _ _ _ (min_le_left _ _))
  rintro _ ⟨i,hi,z,rfl⟩
  have sm : i • g = (i%d) • g + f ((i/d) • t) := by
    rw [map_nsmul,← carry,← mul_smul,Nat.mul_comm (i/d),← add_smul,Nat.mod_add_div]
  refine ⟨i%d,lt_min ((Nat.mod_le _ _).trans_lt hi) (Nat.mod_lt i dp),(i/d) • t+z,?_⟩
  rw [map_add,sm]
  abel_nf

theorem narrow {d : ℕ} (inj : NoRepeat f g d) (small : k ≤ d) : NoRepeat f g k := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have proof := inj (a₁:=(i.castLE small,x)) (a₂:=(j.castLE small,y)) eq
  exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) proof)) (congrArg (fun p : Fin d × K => p.2) proof)

end ModularGame.Ranks
