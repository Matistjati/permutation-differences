import ModularGame.Offers

/-!
# Reindexing changed slots by fresh occurrences
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype G]
  {M F : Matching I G} {x : I → G} {h k u w : G} {i j : I}
  {S T : Finset G} {X : Finset I} {p : G → Offer I G}

theorem Chosen.no_final (a : Chosen M x h k X p S) (mem : i ∈ usedSlots p S)
    (hw : w ∈ S) : assign p S i ≠ (p w).final := by
  obtain ⟨v,hv,hit⟩ := mem_usedSlots.mp mem
  rw [a.owner hv hit]
  intro eq
  have same := a.index hv hw ((p v).take_mem hit) (eq.symm ▸ (p w).final_mem)
  subst v
  exact (a.ready w hw).unused (mem_image.mpr ⟨i,List.mem_toFinset.mpr hit,eq⟩)

theorem Chosen.inj_replaced (a : Chosen M x h k X p S) :
    Set.InjOn (assign p S) ↑(usedSlots p S) := by
  intro i hi j hj eq
  obtain ⟨v,hv,left⟩ := mem_usedSlots.mp hi
  obtain ⟨w,hw,right⟩ := mem_usedSlots.mp hj
  rw [a.owner hv left,a.owner hw right] at eq
  have same := a.index hv hw ((p v).take_mem left) (eq.symm ▸ (p w).take_mem right)
  subst v
  exact (a.ready w hw).inj (List.mem_toFinset.mpr left) (List.mem_toFinset.mpr right) eq

theorem Chosen.image_away (a : Chosen M x h k X p S) (sub : T ⊆ S)
    (mem : i ∈ usedSlots p S) : assign p S i ∉ M.used ∪ closing p T := by
  intro h
  rcases mem_union.mp h with old | new
  · exact disjoint_left.mp a.dis old (a.replaced mem)
  obtain ⟨v,hv,eq⟩ := mem_image.mp new
  exact a.no_final mem (sub hv) eq.symm

theorem Chosen.inj (a : Chosen M x h k X p S) (sub : T ⊆ S) :
    Set.InjOn (assign p S) ↑(M.used ∪ closing p T) := by
  intro i hi j hj eq
  by_cases left : i ∈ usedSlots p S
  · by_cases right : j ∈ usedSlots p S
    · exact a.inj_replaced left right eq
    rw [assign_off right] at eq
    exact (a.image_away sub left (eq.symm ▸ hj)).elim
  rw [assign_off left] at eq
  by_cases right : j ∈ usedSlots p S
  · exact (a.image_away sub right (eq ▸ hi)).elim
  rwa [assign_off right] at eq

theorem Chosen.slots (a : Chosen M x h k X p S) (sub : T ⊆ S) :
    (M.used ∪ closing p T).image (assign p S) =
      (M.used \ usedSlots p S) ∪ (usedSlots p S).image (assign p S) ∪ closing p T := by
  have same : (M.used \ usedSlots p S).image (assign p S) = M.used \ usedSlots p S := by
    apply Eq.trans _ image_id
    exact image_congr (fun _ hi => assign_off (mem_sdiff.mp hi).2)
  have last : (closing p T).image (assign p S) = closing p T := by
    apply Eq.trans _ image_id
    apply image_congr
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact assign_off (fun h => a.final (sub hw) (a.sub h))
  have whole : M.used.image (assign p S) =
      (M.used \ usedSlots p S) ∪ (usedSlots p S).image (assign p S) := by
    conv => lhs; rw [← sdiff_union_of_subset a.sub,image_union,same]
  rw [image_union,whole,last]

theorem Chosen.transfer [Nonempty I] (a : Chosen M x h k X p S) (sub : T ⊆ S)
    (valid : F.Valid (x ∘ assign p S)) (used : F.used = M.used ∪ closing p T) :
    ∃ N : Matching I G, N.Valid x ∧ N.used =
      (M.used \ usedSlots p S) ∪ (usedSlots p S).image (assign p S) ∪ closing p T ∧
      N.used.card = F.used.card ∧
      ∀ i ∈ F.used, N.src (assign p S i) = F.src i := by
  have inj : Set.InjOn (assign p S) ↑F.used := by rw [used]; exact a.inj sub
  obtain ⟨N,ok,eq,src⟩ := Flow.Split.transfer (x:=x) valid inj (fun _ _ => rfl)
  exact ⟨N,ok,eq.trans (by rw [used,a.slots sub]),by rw [eq,card_image_iff.mpr inj],src⟩

end ModularGame.Virtual
