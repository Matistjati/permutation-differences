import ModularGame.OfferGain
import ModularGame.MarkPacking
import Mathlib.Data.Finset.Sum

/-!
# Resource graph on proposals indexed by their distinct endpoints

Every source on a walk and every occurrence it might consume counts
as a resource, including the first source and the final occurrence.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching Endpoints

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]
  {M : Matching I G} {x : I → G} {h k u w : G} {i : I} {b d r : ℕ}
  {S E : Finset G} {X : Finset I} {p : G → Offer I G}

def Offer.resources (M : Matching I G) (o : Offer I G) := o.labels.disjSum (o.sites M)

def conflicts (M : Matching I G) (p : G → Offer I G) (E : Finset G) :=
  (E ×ˢ E).filter (fun a =>
    ¬ Disjoint ((p a.1).resources M) ((p a.2).resources M))

def incidence (M : Matching I G) (p : G → Offer I G) (E : Finset G) (v : I ⊕ G) :=
  E.filter (fun w => v ∈ (p w).resources M)

omit [AddCommGroup G] in
theorem mirror (M : Matching I G) (p : G → Offer I G) (E : Finset G) :
    Mirror (conflicts M p E) := by
  intro u w hw
  obtain ⟨pair,hit⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp pair).symm,fun h => hit h.symm⟩

omit [AddCommGroup G] in
theorem resources_size (M : Matching I G) (o : Offer I G) :
    (o.resources M).card ≤ 2*(o.steps.length+1) := by
  rw [Offer.resources,card_disjSum,two_mul]
  exact Nat.add_le_add o.labels_size (o.sites_size M)

variable [Fintype G]

def markedHoles (M : Matching I G) (x : I → G) (h : G) (p : G → Offer I G) (w : G) :=
  (p w).marked M x h

theorem chosen_of_result (dis : Disjoint M.used X)
    (ready : ∀ w ∈ E, (p w).Valid M x h X w)
    (out : Marks.Result E M.holes (markedHoles M x h p) (conflicts M p E) r k S) :
    Chosen M x h k X p S := by
  have clear (u : G) (hu : u ∈ S) (w : G) (hw : w ∈ S) (ne : u ≠ w) :
      Disjoint ((p u).resources M) ((p w).resources M) := by
    by_contra clash
    exact out.clear hu hw ne (mem_filter.mpr
      ⟨mem_product.mpr ⟨out.sub hu,out.sub hw⟩,clash⟩)
  refine ⟨dis,fun w hw => ready w (out.sub hw),?_,?_,
    fun w hw => mem_holes.mp (out.holes w hw),fun u hu w hw => out.safe w hw u hu⟩
  · intro u hu w hw ne
    exact disjoint_left.mpr fun _ hv hv' =>
      disjoint_left.mp (clear u hu w hw ne) (inr_mem_disjSum.mpr hv) (inr_mem_disjSum.mpr hv')
  · intro u hu w hw ne
    exact disjoint_left.mpr fun _ hv hv' =>
      disjoint_left.mp (clear u hu w hw ne) (inl_mem_disjSum.mpr hv) (inl_mem_disjSum.mpr hv')

variable [Fintype I]

omit [AddCommGroup G] in
theorem covered (M : Matching I G) (p : G → Offer I G) (E : Finset G) :
    Covered E (conflicts M p E) ∅ univ (incidence M p E) := by
  intro u hu w hw hit
  obtain ⟨v,left,right⟩ := not_disjoint_iff.mp (mem_filter.mp hit).2
  exact Or.inr ⟨v,mem_univ _,mem_filter.mpr ⟨hu,left⟩,mem_filter.mpr ⟨hw,right⟩⟩

omit [AddCommGroup G] in
theorem total_incidence (M : Matching I G) (short : ∀ w ∈ E, (p w).steps.length+1 ≤ b) :
    ∑ v, (incidence M p E v).card ≤ (2*b)*E.card := by
  have all (v : I ⊕ G) : (incidence M p E v).card =
      ∑ w ∈ E, if v ∈ (p w).resources M then 1 else 0 := by
    simp [incidence]
  simp only [all]
  rw [sum_comm]
  have line (w : G) (hw : w ∈ E) :
      ∑ v, (if v ∈ (p w).resources M then 1 else 0 : ℕ) ≤ 2*b := by
    simpa using (resources_size M (p w)).trans (Nat.mul_le_mul_left 2 (short w hw))
  simpa [mul_comm] using sum_le_sum line

end ModularGame.Virtual
