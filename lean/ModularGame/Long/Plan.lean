import ModularGame.Long.Line
import ModularGame.Long.PackingBudget
import ModularGame.OfferGain

/-!
# Realizing the compatible representatives

Each walk is provisioned for every possible slot in a final batch.
Different slots use different copies of the generator occurrences.
When lists have been preassigned, all slots may share the same list
because its identity is a tag.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Virtual Matching Flow.Split

variable {I G J V : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [DecidableEq V]
  {M : Matching I G} {x : I → G} {σ : Equiv.Perm G} {h k : G}
  {X Y : Finset I} {S Z : Finset G} {ℓ : ℕ}

structure Series (I G J V : Type*) (ℓ : ℕ) where
  start : J → G
  seen : J → Finset G
  base : J → G
  tags : J → Finset V
  need : J → Fin ℓ → Finset I

namespace Series

variable {P : Series I G J V ℓ}

structure Sound (P : Series I G J V ℓ) (M : Matching I G) (x : I → G)
    (σ : Equiv.Perm G) (h : G) (X : Finset I) : Prop where
  initial : ∀ i, P.start i ∈ M.starts x h
  lines : ∀ i c, Line M x σ (P.start i) (P.base i) (P.need i c) (P.seen i)
  supply : ∀ i c, P.need i c ⊆ X
  starts : ∀ i j, Disjoint (P.tags i) (P.tags j) → P.start i ≠ P.start j
  copies : ∀ i j, Disjoint (P.tags i) (P.tags j) → ∀ c d, c ≠ d →
    Disjoint (P.need i c) (P.need j d)

def sites (P : Series I G J V ℓ) (σ : Equiv.Perm G) (i : J) :=
  footprint σ (P.start i) (P.seen i)

def marking (P : Series I G J V ℓ) (M : Matching I G) (x : I → G) (σ : Equiv.Perm G)
    (h : G) (i : J) := marks M x h (P.sites σ i)

def allTags (P : Series I G J V ℓ) (z : Append.Draw J Z) (i : J) :=
  (P.tags i).disjSum {z i}

def forbidden (M : Matching I G) (x : I → G) (σ : Equiv.Perm G) (h : G) :=
  (M.starts x h).image σ

omit [DecidableEq I] [DecidableEq V] in
theorem marking_size (ok : M.Valid x) (P : Series I G J V ℓ) (σ : Equiv.Perm G)
    (h : G) (i : J) : (P.marking M x σ h i).card ≤ (P.seen i).card + 1 :=
  (marks_card ok h _).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

omit [DecidableEq V] in
theorem Sound.apart (a : P.Sound M x σ h X)
    (clear : ∀ j, Disjoint (P.seen j) (forbidden M x σ h))
    {i j : J} (diff : Disjoint (P.tags i) (P.tags j))
    (distinct : Disjoint (P.seen i) (P.seen j)) :
    Disjoint (P.sites σ i) (P.sites σ j) := by
  have inside {i : J} {w : G} (mem : w ∈ (P.seen i).image σ.symm) : σ w ∈ P.seen i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
    rwa [σ.apply_symm_apply]
  apply disjoint_left.mpr
  intro w hi hj
  rcases mem_insert.mp hi with rfl | old
  · rcases mem_insert.mp hj with equal | visit
    · exact a.starts i j diff equal
    exact disjoint_left.mp (clear j) (inside visit) (mem_image_of_mem σ (a.initial i))
  rcases mem_insert.mp hj with rfl | visit
  · exact disjoint_left.mp (clear i) (inside old) (mem_image_of_mem σ (a.initial j))
  exact disjoint_left.mp distinct (inside old) (inside visit)

omit [DecidableEq V] [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I] in
theorem distinct_tags {z : Append.Draw J Z} {i j : J}
    (diff : Disjoint (P.allTags z i) (P.allTags z j)) :
    Disjoint (P.tags i) (P.tags j) ∧ z i ≠ z j := by
  refine ⟨disjoint_left.mpr fun _ a b => disjoint_left.mp diff
    (inl_mem_disjSum.mpr a) (inl_mem_disjSum.mpr b),?_⟩
  intro eq
  exact disjoint_left.mp diff (inr_mem_disjSum.mpr (mem_singleton_self _))
    (inr_mem_disjSum.mpr (mem_singleton.mpr eq))

end Series

structure Last (x : I → G) (X Y : Finset I) (f : ↥Z → I) : Prop where
  dis : Disjoint X Y
  value : ∀ z, x (f z) = z.val
  avail : ∀ z, f z ∈ Y

variable {f : ↥Z → I} {P : Series I G J V ℓ}

omit [Fintype G] [DecidableEq G] [DecidableEq I] [AddCommGroup G] in
theorem Last.inj (a : Last x X Y f) : Function.Injective f :=
  fun i j h => Subtype.ext ((a.value i).symm.trans ((congrArg x h).trans (a.value j)))

namespace Series

omit [DecidableEq V] in
theorem Sound.one (a : P.Sound M x σ h X) (last : Last x X Y f)
    (z : Append.Draw J Z) (i : J) (c : Fin ℓ) :
    ∃ o : Offer I G, o.Valid M x h (X ∪ Y) (Append.endpoint P.base z i) ∧
      o.labels ⊆ insert (f (z i)) (P.need i c) ∧ o.sites M ⊆ P.sites σ i ∧
      o.start = P.start i ∧ o.last = P.base i ∧ o.final = f (z i) := by
  have fresh : f (z i) ∉ P.need i c :=
    fun mem => disjoint_left.mp last.dis (a.supply i c mem) (last.avail _)
  exact (a.lines i c).close (a.initial _) fresh
    (insert_subset (mem_union_right _ (last.avail _)) ((a.supply i c).trans subset_union_left))
    (by rw [last.value]; rfl)

omit [DecidableEq V] in
theorem Sound.separate (a : P.Sound M x σ h X) (last : Last x X Y f)
    {z : Append.Draw J Z} {i j : J} {c d : Fin ℓ} (ne : c ≠ d)
    (diff : Disjoint (P.allTags z i) (P.allTags z j)) :
    Disjoint (insert (f (z i)) (P.need i c)) (insert (f (z j)) (P.need j d)) := by
  obtain ⟨dis,neq⟩ := distinct_tags diff
  apply disjoint_left.mpr
  intro v hi hj
  rcases mem_insert.mp hi with rfl | old
  · rcases mem_insert.mp hj with eq | hit
    · exact neq (last.inj eq)
    exact disjoint_left.mp last.dis (a.supply j d hit) (last.avail _)
  rcases mem_insert.mp hj with rfl | hit
  · exact disjoint_left.mp last.dis (a.supply i c old) (last.avail _)
  exact disjoint_left.mp (a.copies i j dis c d ne) old hit

/-- Every selected offer is a reduced route on its sampled footprint, with its sampled
start, base and last occurrence. The injection gives the distinct copy used at each
endpoint, even if a route drops some of its reserved occurrences. -/
def Sourced (P : Series I G J V ℓ) (M : Matching I G) (σ : Equiv.Perm G)
    (f : ↥Z → I) (z : Append.Draw J Z) (r : G → J) (S : Finset G)
    (p : G → Offer I G) : Prop :=
  ∃ color : ↥S ↪ Fin ℓ, ∀ w : ↥S,
    (p w.val).labels ⊆ insert (f (z (r w.val))) (P.need (r w.val) (color w)) ∧
    (p w.val).sites M ⊆ P.sites σ (r w.val) ∧ (p w.val).start = P.start (r w.val) ∧
    (p w.val).last = P.base (r w.val) ∧ (p w.val).final = f (z (r w.val))

omit [DecidableEq V] in
theorem Sound.assigned [Nonempty I] (a : P.Sound M x σ h X) (last : Last x X Y f)
    (free : Disjoint M.used (X ∪ Y))
    (clear : ∀ j, Disjoint (P.seen j) (forbidden M x σ h))
    {z : Append.Draw J Z} {r : G → J}
    (ready : Compatible M.holes (Append.endpoint P.base z) r (P.allTags z)
      P.seen (P.marking M x σ h) k S) (size : S.card ≤ ℓ) :
    ∃ p, Chosen M x h k (X ∪ Y) p S ∧ P.Sourced M σ f z r S p := by
  classical
  let color : ↥S ↪ Fin ℓ := (Function.Embedding.nonempty_of_card_le
    (by simpa using size : Fintype.card ↥S ≤ Fintype.card (Fin ℓ))).some
  choose o ho using a.one last z
  let p := fun w => if hw : w ∈ S then o (r w) (color ⟨w,hw⟩)
    else (⟨0,[],0,Classical.arbitrary I,id⟩ : Offer I G)
  have eq (w : G) (hw : w ∈ S) : p w = o (r w) (color ⟨w,hw⟩) := dite_eq_left hw
  refine ⟨p,⟨free,?_,?_,?_,fun w hw => mem_holes.mp (ready.holes w hw),?_⟩,?_⟩
  · intro w hw
    rw [eq w hw]
    have tmp := (ho (r w) (color ⟨w,hw⟩)).1
    rw [ready.finish w hw] at tmp
    exact tmp
  · intro u hu w hw ne
    change Disjoint ((p u).sites M) ((p w).sites M)
    rw [eq u hu,eq w hw]
    exact Disjoint.mono (ho _ _).2.2.1 (ho _ _).2.2.1
      (a.apart clear (distinct_tags (ready.resources hu hw ne)).1 (ready.vertices hu hw ne))
  · intro u hu w hw ne
    change Disjoint (p u).labels (p w).labels
    rw [eq u hu,eq w hw]
    exact Disjoint.mono (ho _ _).2.1 (ho _ _).2.1 (a.separate last
      (fun e => ne (congrArg Subtype.val (color.injective e))) (ready.resources hu hw ne))
  · intro u hu w hw hit
    rw [eq w hw] at hit
    obtain ⟨hole,v,hv,reach⟩ := mem_filter.mp hit
    exact ready.safe w hw u hu (mem_filter.mpr ⟨hole,v,(ho _ _).2.2.1 hv,reach⟩)
  refine ⟨color,?_⟩
  intro w
  rw [eq w.val w.property]
  exact (ho _ _).2

omit [DecidableEq V] in
theorem Sound.chosen [Nonempty I] (a : P.Sound M x σ h X) (last : Last x X Y f)
    (free : Disjoint M.used (X ∪ Y))
    (clear : ∀ j, Disjoint (P.seen j) (forbidden M x σ h))
    {z : Append.Draw J Z} {r : G → J}
    (ready : Compatible M.holes (Append.endpoint P.base z) r (P.allTags z)
      P.seen (P.marking M x σ h) k S) (size : S.card ≤ ℓ) :
    ∃ p, Chosen M x h k (X ∪ Y) p S := by
  obtain ⟨p,out,_⟩ := a.assigned last free clear ready size
  exact ⟨p,out⟩

end Series
end ModularGame.Long
