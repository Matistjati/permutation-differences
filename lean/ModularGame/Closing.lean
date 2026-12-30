import ModularGame.Patches

/-!
# Closing the nontruncated walks

Left indices name the destinations occupied immediately after the
patches. Right indices are fresh occurrences for the remaining final
labels. The standard shared-reflection insertion routine closes them.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split
open Matching

variable {J G : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]
  {D T A : Finset G} {σ : Equiv.Perm G} {h : G} {W : Finset J}
  {w : J → Journey T σ} {t u y : J → G} {p : J → Patch G} {C : ℕ}

def middle (A : Finset G) (σ : Equiv.Perm G) (W : Finset J) (p : J → Patch G) :
    Matching (G ⊕ J) G :=
  ⟨(active A W p).image Sum.inl,Sum.elim (patched σ W p) (fun _ => 0)⟩

def labels (σ : Equiv.Perm G) (W : Finset J) (p : J → Patch G) (y : J → G) : G ⊕ J → G :=
  Sum.elim (fun q => q - patched σ W p q) y

def action (w : J → Journey T σ) (u : J → G) (i : J) : Triple (G ⊕ J) G :=
  (.inr i,u i,pendingSource w i)

def finalBatch (W : Finset J) (w : J → Journey T σ) (u : J → G) (p : J → Patch G) :=
  (closeSet W p).image (action w u)

theorem Family.middle_valid (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) :
    (middle A σ W p).Valid (labels σ W p y) := by
  obtain ⟨inj,_,_,_⟩ := family.injective run
  have e (q : G) : (middle A σ W p).dest (labels σ W p y) (.inl q) = q := by
    change patched σ W p q + (q - patched σ W p q) = q
    abel
  constructor
  · intro a ha b hb eq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    exact congrArg Sum.inl (inj hv hz eq)
  · intro a ha b hb eq
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp hb
    rw [e,e] at eq
    exact congrArg Sum.inl eq

theorem Family.ready (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) :
    Packed (finalBatch W w u p) ∧ ∀ a ∈ finalBatch W w u p,
      (middle A σ W p).Ready (labels σ W p y) h a := by
  obtain ⟨_,inj,dis,cover⟩ := family.injective run
  have room (i : J) (hi : i ∈ W) :
      u i ∉ (active A W p).image (patched σ W p) ∪
        (closeSet W p).image (pendingSource w) := by
    rw [cover]
    intro bad
    rcases mem_union.mp bad with old | new
    · exact family.free i hi old
    · obtain ⟨j,hj,e⟩ := mem_image.mp new
      exact family.apart j hj i hi e
  have away (i : J) (hi : i ∈ closeSet W p) (j : J) (hj : j ∈ closeSet W p) :
      u i ≠ pendingSource w j :=
    fun e => room i (mem_filter.mp hi).1 (mem_union_right _ (mem_image.mpr ⟨j,hj,e.symm⟩))
  constructor
  · intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have d : i ≠ j := fun e => ne (congrArg (action w u) e)
    exact ⟨fun e => d (Sum.inr.inj e),
      fun e => d (family.partners (mem_filter.mp hi).1 (mem_filter.mp hj).1 e),
      away i hi j hj,(away j hj i hi).symm,fun e => d (inj hi hj e)⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have mem := (mem_filter.mp hi).1
    refine ⟨?_,?_,?_,away i hi i hi,?_⟩
    · simp [action,middle]
    · intro a ha eq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact room i mem (mem_union_left _ (mem_image.mpr ⟨v,hv,eq⟩))
    · intro a ha eq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact disjoint_left.mp dis (mem_image.mpr ⟨v,hv,eq⟩) (mem_image_of_mem _ hi)
    · change h = y i + u i + σ.symm (w i).finish
      rw [← family.axis i mem]
      abel

variable [Fintype G]

theorem Family.close (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) :
    ∃ (N : Matching (G ⊕ J) G) (z : ℕ),
      Exec (labels σ W p y) (middle A σ W p) N z ∧ N.Valid (labels σ W p y) ∧
      N.used = (active A W p).image Sum.inl ∪ (closeSet W p).image Sum.inr ∧
      N.used.card = A.card + W.card ∧ z ≤ Fintype.card G := by
  let B := finalBatch W w u p
  have ok := family.middle_valid run
  obtain ⟨pack,ready⟩ := family.ready run
  have e := batch_exec (h:=h) ok B.toList B.nodup_toList
    (by simpa using pack) (by simpa using ready)
  rw [toList_toFinset] at e
  obtain ⟨exec,slots,_⟩ := e
  have eq : indices B = (closeSet W p).image (Sum.inr : J → G ⊕ J) := by
    unfold B finalBatch indices
    rw [image_image]
    rfl
  rw [eq] at slots
  refine ⟨_,_,exec,exec.valid ok,slots,?_,(batchWork_le ok pack ready).trans ok.card_used_le⟩
  have dis : Disjoint ((active A W p).image (Sum.inl : G → G ⊕ J))
      ((closeSet W p).image Sum.inr) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    simp at hx'
  rw [slots,show (middle A σ W p).used = (active A W p).image Sum.inl from rfl,card_union_of_disjoint dis,
    card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective]
  exact family.active_size run

end ModularGame.Flow.Split
