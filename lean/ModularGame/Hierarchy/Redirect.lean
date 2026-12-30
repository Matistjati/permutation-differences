import ModularGame.Hierarchy.Levels
import ModularGame.Actual

/-!
# Updating the partial assignment

Delete every edge at a selected occupied head and at an occupied
tail of a kept step. In a closed batch these are precisely the
selected heads. A path has at most one exceptional occupied tail.
An extension of the new assignment can leave the old completing
permutation unchanged outside the touched vertices.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

structure State (G : Type*) where
  S : Finset G
  σ : Equiv.Perm G

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
  {M N : State G} {p x : ℕ → G} {F B : Block} {R A : Finset G} {r D : ℕ}

def State.label (M : State G) (v : G) := M.σ v - v

def State.count (M : State G) := freq M.S M.label

omit [AddCommGroup G] in
section
def keep (M : State G) (p : ℕ → G) (F : Block) := F.filter fun i => head p i ∈ M.S

def remove (M : State G) (p : ℕ → G) (B : Block) :=
  B.image (head p) ∪ (B.image p ∩ M.S)

theorem keep_sub (M : State G) (p : ℕ → G) (F : Block) :
    keep M p F ⊆ F := filter_subset _ _

theorem remove_sub (M : State G) (p : ℕ → G) (F : Block) :
    remove M p (keep M p F) ⊆ M.S :=
  union_subset (image_subset_iff.mpr fun _ hi => (mem_filter.mp hi).2) inter_subset_right

theorem heads (M : State G) (p : ℕ → G) (F : Block) :
    (keep M p F).image (head p) = (F.image (head p)) ∩ M.S := by
  ext v
  simp [keep,mem_image]
  grind

theorem remove_closed (M : State G) (c : Closed p (head p) F) :
    remove M p (keep M p F) = (keep M p F).image (head p) := by
  rw [remove,union_eq_left]
  rw [heads,← c.images]
  exact inter_subset_inter (image_mono p (keep_sub M p F)) (Subset.refl _)

theorem remove_path {a b : G} (M : State G) (q : Path p (head p) a b F) :
    remove M p (keep M p F) ⊆ insert a ((keep M p F).image (head p)) := by
  rw [remove,heads]
  apply union_subset (subset_insert _ _)
  intro v hv
  obtain ⟨tail,occ⟩ := mem_inter.mp hv
  rcases mem_insert.mp (q.boundary (image_mono p (keep_sub M p F) tail)) with eq | inside
  · exact mem_insert.mpr (Or.inl eq)
  exact mem_insert_of_mem (mem_inter.mpr ⟨inside,occ⟩)

theorem target_count (active : A ⊆ M.S) (inj : Set.InjOn (head p) ↑F) :
    weight (visit A p) F ≤ (remove M p (keep M p F) ∩ A).card := by
  let T := F.filter (fun i => head p i ∈ A)
  have size : weight (visit A p) F = T.card := (card_filter _ _).symm
  rw [size,← card_image_of_injOn (f:=head p) (inj.mono (show ↑T ⊆ (↑F : Set ℕ) from
    filter_subset _ _))]
  apply card_le_card
  apply image_subset_iff.mpr
  intro i hi
  obtain ⟨here,marked⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨mem_union_left _ (mem_image_of_mem _
    (mem_filter.mpr ⟨here,active marked⟩)),marked⟩

def combine (B : Block) (S : Finset G) (u : ℕ → G) : ↥B ⊕ ↥S → G :=
  Sum.elim (fun i => u i.val) (fun v => v.val)

theorem combine_injective {S : Finset G} {u : ℕ → G}
    (inj : Set.InjOn u ↑B) (apart : Disjoint (B.image u) S) :
    Function.Injective (combine B S u) := by
  have ne (i : ↥B) (v : ↥S) : u i.val ≠ v.val := by
    intro eq
    exact disjoint_left.mp apart (mem_image.mpr ⟨_,i.property,eq⟩) v.property
  rintro (i|v) (j|w) h
  · exact congrArg Sum.inl (Subtype.ext (inj i.property j.property h))
  · exact False.elim (ne i w h)
  · exact False.elim (ne j v h.symm)
  exact congrArg Sum.inr (Subtype.ext h)

def touched (p : ℕ → G) (B : Block) := B.image p ∪ B.image (head p)

structure Redirect (M N : State G) (p : ℕ → G) (B : Block) (R : Finset G) : Prop where
  inside : R ⊆ M.S
  domain : N.S = (M.S \ R) ∪ B.image p
  left : Set.InjOn p ↑B
  right : Set.InjOn (head p) ↑B
  away : Disjoint (M.S \ R) (touched p B)
  fresh : ∀ i ∈ B, N.σ (p i) = M.σ (head p i)
  rest : ∀ v ∉ touched p B, N.σ v = M.σ v

variable [Fintype G]

theorem redirect (M : State G) (left : Set.InjOn p ↑F) (right : Set.InjOn (head p) ↑F) :
    ∃ N, Redirect M N p (keep M p F) (remove M p (keep M p F)) := by
  let B := keep M p F
  let R := remove M p B
  let S := (touched p B)ᶜ
  have inj := left.mono (show ↑B ⊆ (↑F : Set ℕ) from keep_sub _ _ _)
  have inj' := right.mono (show ↑B ⊆ (↑F : Set ℕ) from keep_sub _ _ _)
  have no : Disjoint (touched p B) S := disjoint_compl_right
  obtain ⟨π,e⟩ := Equiv.Perm.exists_extending_pair (combine B S p) (combine B S (head p))
    (combine_injective inj (no.mono_left subset_union_left))
    (combine_injective inj' (no.mono_left subset_union_right))
  refine ⟨⟨(M.S \ R) ∪ B.image p,π.trans M.σ⟩,
    remove_sub _ _ _,rfl,inj,inj',?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro v hv ha
    obtain ⟨occ,ne⟩ := mem_sdiff.mp hv
    rcases mem_union.mp ha with tail|hd
    · exact ne (mem_union_right _ (mem_inter.mpr ⟨tail,occ⟩))
    exact ne (mem_union_left _ hd)
  · intro i hi
    exact congrArg M.σ (e (.inl ⟨i,hi⟩))
  intro v hv
  exact congrArg M.σ (e (.inr ⟨v,mem_compl.mpr hv⟩))

omit [Fintype G] in
theorem Redirect.size (q : Redirect M N p B R) : N.S.card + R.card = M.S.card + B.card := by
  rw [q.domain,card_union_of_disjoint (q.away.mono_right subset_union_left),
    card_image_of_injOn q.left,add_right_comm,card_sdiff_add_card_eq_card q.inside]

end

theorem Redirect.count (q : Redirect M N p B R) (walk : ∀ i ∈ B, p i + x i = M.σ (head p i))
    (d : G) : N.count d + freq R M.label d = M.count d + freq B x d := by
  have same : freq (M.S \ R) N.label d = freq (M.S \ R) M.label d := by
    unfold freq
    apply congrArg Finset.card
    apply filter_congr
    intro v hv
    rw [State.label,State.label,q.rest _ (disjoint_left.mp q.away hv)]
  have fresh : freq (B.image p) N.label d = freq B x d := by
    rw [freq,card_filter,sum_image q.left,freq,card_filter]
    apply sum_congr rfl
    intro i hi
    rw [State.label,q.fresh i hi,← walk i hi,add_sub_cancel_left]
  unfold State.count
  rw [q.domain,degree_union (q.away.mono_right subset_union_left),fresh,same,
    add_right_comm,degree_diff q.inside]

end ModularGame.Hierarchy
