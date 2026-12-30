import ModularGame.Long.ListBuild

/-!
# Proposals from the list experiment

The tags include individual first-label indices, the source
and the list identity. The payment of a walk charges its
whole list even if only a short prefix contributes.
-/
open scoped Classical
open Finset
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples Matching Flow.Split

variable {α β G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [DecidableEq β] {M : Matching I G} {x : I → G} {σ : Equiv.Perm G}
  {h : G} {X Y Z : Finset I} {U W : Finset G} {j r Q ℓ d : ℕ}
  {B : β → Finset I} {g : β → ℕ → I}

abbrev Kept (W : Finset G) (σ : Equiv.Perm G) (y : α → G) (l : β → ℕ → G) (h : G)
    (z : BatchDraws α β U Q j r) := ↥(retained W σ y l h z)

def bundle (W : Finset G) (σ : Equiv.Perm G) (x : I → G) (B : β → Finset I)
    (g : β → ℕ → I) (h : G) (z : BatchDraws ↥X β U Q j r) (ℓ : ℕ) :
    Series I G (Kept W σ (values x X) (project x g) h z) ((↥X ⊕ G) ⊕ β) ℓ :=
  let y := values x X
  let l := project x g
  let first (i : Kept W σ y l h z) := h-i.val.1.val
  ⟨first,
    fun i => initialVisits σ y (first i) (packets z i.val) ∪
      suffix σ (endpoint σ y (first i) j (packets z i.val)) (l (z i.val).1) r,
    fun i => σ.symm (dest σ y (first i) (packets z i.val) (l (z i.val).1) (z i.val).2.1.val),
    fun i => (firstTags (first i) (packets z i.val)).disjSum {(z i.val).1},
    fun i _ => labels Subtype.val (packets z i.val) ∪ B (z i.val).1⟩

omit [Fintype G] [DecidableEq G] [AddCommGroup G] [DecidableEq β] in
theorem split_tags {V : Type*} {A D : Finset V} {a b : β}
    (dis : Disjoint (A.disjSum {a}) (D.disjSum {b})) : Disjoint A D ∧ a ≠ b := by
  refine ⟨disjoint_left.mpr fun _ x y => disjoint_left.mp dis (inl_mem_disjSum.mpr x)
    (inl_mem_disjSum.mpr y),?_⟩
  intro eq
  exact disjoint_left.mp dis (inr_mem_disjSum.mpr (mem_singleton_self _))
    (inr_mem_disjSum.mpr (mem_singleton.mpr eq))

omit [DecidableEq β] in
theorem Lists.inputs (a : Lists Y B g r) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (sub : M.vacant x ⊆ W) (h : G) (z : BatchDraws ↥X β (M.vacant x) Q j r) (ℓ : ℕ) :
    (bundle W σ x B g h z ℓ).Inputs M x σ h (X ∪ Y) Z (entry x Z) (ticket X Z B j) := by
  refine ⟨s.ok,⟨?_,?_,?_,?_,?_⟩,s.last,s.free,?_⟩
  · intro i
    rw [starts_eq]
    exact mem_image.mpr ⟨i.val.1.val,i.val.1.property,rfl⟩
  · intro i _
    exact a.walk s ext sub (mem_filter.mp i.property).2
  · intro i _
    exact union_subset_union (labels_sub _) (a.available _)
  · intro i j dis
    exact (first_disjoint (split_tags dis).1).1
  · intro i j dis c d _
    obtain ⟨first,ne⟩ := split_tags dis
    have old := (first_disjoint first).2
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨old,s.left.mono (labels_sub _) (a.available _)⟩,
       disjoint_union_right.mpr ⟨s.left.symm.mono (a.available _) (labels_sub _),a.apart _ _ ne⟩⟩
  intro i _ v
  exact ⟨_,labels_sub _,labels_size _ _,_,s.last.avail v,(z i.val).1,Subset.rfl⟩

variable {z : BatchDraws ↥X β U Q j r}

omit [Fintype G] [DecidableEq β] in
theorem short (B : β → Finset I) (g : β → ℕ → I) (ℓ : ℕ)
    (i : Kept W σ (values x X) (project x g) h z) :
    ((bundle W σ x B g h z ℓ).seen i).card + 1 ≤ j+r+3 := by
  apply Nat.add_le_add_right ((card_union_le _ _).trans
    ((Nat.add_le_add (visits_size _ _ _ _) (suffix_size _ _ _ _)).trans (by omega)))

omit [Fintype G] [DecidableEq β] in
theorem small (B : β → Finset I) (g : β → ℕ → I) (ℓ : ℕ)
    (i : Kept W σ (values x X) (project x g) h z) :
    ((bundle W σ x B g h z ℓ).tags i).card + 1 ≤ j+4 := by
  simp only [bundle,card_disjSum,card_singleton]
  exact Nat.add_le_add_right (Nat.add_le_add_right (first_size _ _) _) _

omit [Fintype G] in
theorem cap (B : β → Finset I) (g : β → ℕ → I) (ℓ : ℕ)
    (init : Low (uses U Q j σ (values x X) h) d (packets z))
    (lists : Low (selected (Index U Q) β) d (identities z))
    (W : Finset G) (v : (↥X ⊕ G) ⊕ β) :
    (crowd (bundle W σ x B g h z ℓ).tags v).card ≤ d := by
  let K := Kept W σ (values x X) (project x g) h z
  have inj : Function.Injective (fun i : K => i.val) := Subtype.val_injective
  apply concat_cap (first_cap init inj) _ v
  intro b
  exact (crowd_mono inj (fun _ => Subset.rfl) b).trans (identity_cap lists b)

end ModularGame.Long.ListWalk
