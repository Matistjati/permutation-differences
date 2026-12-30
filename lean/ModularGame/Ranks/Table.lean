import ModularGame.Ranks.Window
import ModularGame.Ranks.Spans

/-!
# Exact tables for finding surviving pairs inside a part
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution ModularGame.Dense

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def signal (S : Finset G) (x : G) : ℤ := if x ∈ S then 1 else 0

def firsts (S I : Finset G) (w : G) :=
  (S ∩ I).filter fun a => w-a ∈ S

def diagonal (S I : Finset G) (w : G) :=
  (S ∩ I).filter fun a => a+a=w

theorem conv_firsts (S I : Finset G) (w : G) :
    Convolution.conv (signal (S ∩ I)) (signal S) w = ((firsts S I w).card : ℤ) := by
  rw [Convolution.conv,firsts,card_filter,Nat.cast_sum]
  rw [← sum_filter_of_ne (p:=fun x => x ∈ S ∩ I)
    (by intro x _ ne; by_contra h; simp [signal,h] at ne)]
  rw [filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun x hx => by
    by_cases h : w-x ∈ S <;> simp [signal,hx,h]

omit [Fintype G] in
theorem off_diagonal (S I : Finset G) (w : G) :
    (localPairs S w I).card = ((firsts S I w).filter fun a => a ≠ w-a).card := by
  apply card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hit,inside⟩ := mem_filter.mp hp
    obtain ⟨left,right,apart,sum⟩ := mem_available.mp hit
    have e : w-p.1=p.2 := by rw [← sum,add_sub_cancel_left]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨left,inside⟩,e.symm ▸ right⟩,
      by rwa [e]⟩
  · intro p hp q hq e
    have pe := (mem_available.mp (mem_filter.mp hp).1).2.2.2
    have qe := (mem_available.mp (mem_filter.mp hq).1).2.2.2
    rw [e] at pe
    exact Prod.ext e (add_left_cancel (pe.trans qe.symm))
  intro a ha
  obtain ⟨hit,apart⟩ := mem_filter.mp ha
  obtain ⟨inside,right⟩ := mem_filter.mp hit
  obtain ⟨left,part⟩ := mem_inter.mp inside
  refine ⟨(a,w-a),mem_filter.mpr ⟨mem_available.mpr ⟨left,right,apart,?_⟩,part⟩,rfl⟩
  exact add_sub_cancel _ _

theorem local_table (S I : Finset G) (w : G) :
    Convolution.conv (signal (S ∩ I)) (signal S) w - ((diagonal S I w).card : ℤ) = ((localPairs S w I).card : ℤ) := by
  have eq : ((firsts S I w).filter fun a => a=w-a) = diagonal S I w := by
    ext x
    simp only [firsts,diagonal,mem_filter,eq_sub_iff_add_eq]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨inS,e⟩
    exact ⟨⟨inS,by rw [← e,add_sub_cancel_left]; exact (mem_inter.mp inS).1⟩,e⟩
  rw [conv_firsts,off_diagonal,← eq,sub_eq_iff_eq_add',← Nat.cast_add,card_filter_add_card_filter_not]

end ModularGame.Ranks
