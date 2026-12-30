import ModularGame.Truncation

/-!
# Applying compatible patches

The path destinations are disjoint, so the resulting source assignment
is well defined. A cardinality identity then proves injectivity and
freeness of the remaining terminal sources in one step.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {J G : Type*} [AddCommGroup G] [DecidableEq G]
  {D T A : Finset G} {σ : Equiv.Perm G} {h : G} {W : Finset J}
  {w : J → Journey T σ} {t u y : J → G} {p : J → Patch G} {C : ℕ}

structure Family (A D : Finset G) (W : Finset J) (w : J → Journey T σ)
    (t u y : J → G) (h : G) (C : ℕ) : Prop where
  moves : T ⊆ D
  first : ∀ i ∈ W, (w i).start-t i ∈ D
  last : ∀ i ∈ W, y i ∈ D
  short : ∀ i ∈ W, (w i).length ≤ 4*C
  simple : ∀ i ∈ W, ∀ q, (w i).visits q ≤ 1
  disjoint : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ q, (w i).visits q = 0 ∨ (w j).visits q = 0
  fresh : ∀ i ∈ W, t i ∉ A.image σ.symm
  free : ∀ i ∈ W, u i ∉ A.image σ.symm
  apart : ∀ i ∈ W, ∀ j ∈ W, t i ≠ u j
  starts : Set.InjOn t (↑W : Set J)
  partners : Set.InjOn u (↑W : Set J)
  axis : ∀ i ∈ W, σ.symm (w i).finish + y i + u i = h

def Applied (A D : Finset G) (W : Finset J) (w : J → Journey T σ)
    (t : J → G) (p : J → Patch G) := ∀ i ∈ W, Patches A D (w i) (t i) (p i)

theorem Family.apply (family : Family A D W w t u y h C) :
    ∃ p, Applied A D W w t p := by
  classical
  have one (i : J) : ∃ a : Patch G, i ∈ W → Patches A D (w i) (t i) a := by
    by_cases hi : i ∈ W
    · obtain ⟨z,hz⟩ := patch_exists family.moves (family.simple i hi) A (family.first i hi)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨⟨∅,id,false⟩,fun e => (hi e).elim⟩
  choose p hp using one
  exact ⟨p,hp⟩

def touched (W : Finset J) (p : J → Patch G) := W.biUnion (fun i => (p i).touch)
def closeSet (W : Finset J) (p : J → Patch G) := W.filter (fun i => (p i).close)
def pendingSource (w : J → Journey T σ) (i : J) := σ.symm (w i).finish
def active (A : Finset G) (W : Finset J) (p : J → Patch G) := touched W p ∪ A

open scoped Classical in
def patched (σ : Equiv.Perm G) (W : Finset J) (p : J → Patch G) (v : G) :=
  if e : ∃ i ∈ W, v ∈ (p i).touch then (p e.choose).src v else σ.symm v

theorem Family.disjoint_patches (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) :
    (↑W : Set J).PairwiseDisjoint (fun i => (p i).touch) := by
  intro i hi j hj ne
  exact disjoint_left.mpr fun v vi vj =>
    (family.disjoint i hi j hj ne v).elim (Nat.ne_of_gt ((run i hi).visited _ vi))
      (Nat.ne_of_gt ((run j hj).visited _ vj))

theorem Family.active_size (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) :
    (active A W p).card + (closeSet W p).card = A.card + W.card := by
  have dis := family.disjoint_patches run
  have interdis : (↑W : Set J).PairwiseDisjoint (fun i => (p i).touch ∩ A) :=
    fun i hi j hj ne => (dis hi hj ne).mono inter_subset_left inter_subset_left
  have size := sum_congr (s₁:=W) rfl (fun i hi => (run i hi).size)
  rw [sum_add_distrib,sum_add_distrib,← card_biUnion dis,← card_biUnion interdis,
    sum_boole,Nat.cast_id,sum_const,smul_eq_mul,mul_one] at size
  have e : W.biUnion (fun i => (p i).touch ∩ A) = touched W p ∩ A := by
    ext v
    simp [touched]
    tauto
  rw [e] at size
  change (touched W p).card + (closeSet W p).card = (touched W p ∩ A).card + W.card at size
  have eq := card_union_add_card_inter (touched W p) A
  unfold active
  omega

theorem Family.on_patch (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) {i : J} (hi : i ∈ W) {v : G} (hv : v ∈ (p i).touch) :
    patched σ W p v = (p i).src v := by
  have ex : ∃ j ∈ W, v ∈ (p j).touch := ⟨i,hi,hv⟩
  rw [patched,dite_eq_left ex]
  have e : ex.choose = i := by
    by_contra ne
    exact disjoint_left.mp (family.disjoint_patches run ex.choose_spec.1 hi ne)
      ex.choose_spec.2 hv
  rw [e]

omit [AddCommGroup G] in
theorem off_patch {v : G} (hv : v ∉ touched W p) : patched σ W p v = σ.symm v := by
  rw [patched,dite_eq_right (fun h => hv (mem_biUnion.mpr h))]

theorem Family.placed (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) {v : G} (hv : v ∈ touched W p) :
    v - patched σ W p v ∈ D := by
  obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hv
  rw [family.on_patch run hi hit]
  exact (run _ hi).placed _ hit

theorem Family.size (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) : (touched W p).card ≤ W.card * (4*C) := by
  unfold touched
  apply card_biUnion_le.trans
  simpa only [smul_eq_mul] using sum_le_card_nsmul W _ (4*C)
    (fun i hi => (run i hi).length.trans (family.short i hi))

theorem Family.cover (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) :
    A.image σ.symm ∪ W.image t ⊆
      (active A W p).image (patched σ W p) ∪ (closeSet W p).image (pendingSource w) := by
  have inside (i : J) (hi : i ∈ W) :
      (p i).touch.image (p i).src ⊆ (active A W p).image (patched σ W p) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨q,mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hq⟩),
      family.on_patch run hi hq⟩
  intro v hv
  rcases mem_union.mp hv with old | start
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp old
    by_cases changed : q ∈ touched W p
    · obtain ⟨i,hi,hit⟩ := mem_biUnion.mp changed
      rcases (run i hi).old _ hit hq with placed | ended
      · exact mem_union_left _ (inside _ hi placed)
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ended.1⟩,
          congrArg σ.symm ended.2.symm⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨q,mem_union_right _ hq,off_patch changed⟩)
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp start
    exact mem_union_left _ (inside _ hi (run _ hi).root)

theorem Family.injective (family : Family A D W w t u y h C)
    (run : Applied A D W w t p) :
    let S := active A W p
    let V := closeSet W p
    let f := patched σ W p
    let g := pendingSource w
    Set.InjOn f (↑S : Set G) ∧ Set.InjOn g (↑V : Set J) ∧
      Disjoint (S.image f) (V.image g) ∧
      S.image f ∪ V.image g = A.image σ.symm ∪ W.image t := by
  intro S V f g
  have dis : Disjoint (A.image σ.symm) (W.image t) := by
    apply disjoint_left.mpr
    intro v hv start
    obtain ⟨i,hi,rfl⟩ := mem_image.mp start
    exact family.fresh i hi hv
  have size : (A.image σ.symm ∪ W.image t).card = S.card + V.card := by
    rw [card_union_of_disjoint dis,card_image_of_injective _ σ.symm.injective,
      card_image_iff.mpr family.starts]
    exact (family.active_size run).symm
  have sub : A.image σ.symm ∪ W.image t ⊆ S.image f ∪ V.image g := family.cover run
  have a : (S.image f).card ≤ S.card := card_image_le
  have b : (V.image g).card ≤ V.card := card_image_le
  have up := card_union_le (S.image f) (V.image g)
  have lo := card_le_card sub
  exact ⟨card_image_iff.mp (by omega),card_image_iff.mp (by omega),
    card_union_eq_card_add_card.mp (by omega),(eq_of_subset_of_card_le sub (by omega)).symm⟩

end ModularGame.Flow.Split
