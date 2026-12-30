import ModularGame.VirtualRoute

/-!
# Rearrangement at the visited destinations

Within the walks, the transferred sources and the designated last
vertices together occupy exactly the old vertices and the starts.
Each of the two new families is injective, and they are disjoint.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype G]
  {M : Matching I G} {x y : I → G} {h k v : G}
  {B : Finset (Triple I G)} {start : Triple I G → G} {trail : Triple I G → List I}
  {a b : Triple I G} {i : I}

structure Layout (M : Matching I G) (x y : I → G) (B : Finset (Triple I G))
    (start : Triple I G → G) (trail : Triple I G → List I) : Prop where
  cover : (touched B trail).image (M.exchange x y).src ∪ ends B =
    B.image start ∪ (touched B trail).image M.src
  inj : Set.InjOn (M.exchange x y).src ↑(touched B trail)
  last : Set.InjOn (fun a => a.2.2) (↑B : Set (Triple I G))
  apart : Disjoint ((touched B trail).image (M.exchange x y).src) (ends B)

theorem Family.layout (r : Family M x y h k B start trail) (ok : M.Valid x) :
    Layout M x y B start trail := by
  let W := touched B trail
  let A := W.image (M.exchange x y).src
  let E := ends B
  let T := B.image start
  let S := W.image M.src
  have line (a : Triple I G) (ha : a ∈ B) :
      start a ∈ A ∪ E ∧ ∀ i ∈ trail a, M.src i ∈ A ∪ E :=
    Virtual.cover (r.routes a ha) (fun i hi => mem_union_left _ (mem_image_of_mem _
      (mem_touched.mpr ⟨a,ha,hi⟩))) (mem_union_right _ (mem_image_of_mem _ ha))
  have sub : T ∪ S ⊆ A ∪ E := by
    intro v hv
    rcases mem_union.mp hv with fromStart | fromStep
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp fromStart
      exact (line a ha).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp fromStep
    obtain ⟨a,ha,hit⟩ := mem_touched.mp hi
    exact (line a ha).2 _ hit
  have ts : (T ∪ S).card = B.card + W.card := by
    rw [card_union_of_disjoint r.separate,card_image_iff.mpr r.first,
      card_image_iff.mpr (ok.left.mono r.sub)]
  have l := card_le_card sub
  have h := card_union_le A E
  have la : A.card ≤ W.card := card_image_le
  have le : E.card ≤ B.card := card_image_le
  refine ⟨(eq_of_subset_of_card_le sub (by omega)).symm,
    card_image_iff.mp (by change A.card = W.card; omega),
    card_image_iff.mp (by change E.card = B.card; omega),?_⟩
  apply card_union_eq_card_add_card.mp
  change (A ∪ E).card = A.card + E.card
  omega

theorem Family.kept (r : Family M x y h k B start trail) (hi : i ∈ M.used)
    (out : i ∉ touched B trail) : (M.exchange x y).src i = M.src i := by
  change M.src i + x i - y i = M.src i
  rw [r.old i hi out,add_sub_cancel_right]

theorem Family.transferred (r : Family M x y h k B start trail) (ok : M.Valid x)
    (hit : i ∈ touched B trail) : ¬ guards M x h B ((M.exchange x y).src i) :=
  r.away (by rw [← (r.layout ok).cover]; exact mem_union_left _ (mem_image_of_mem _ hit))

theorem Family.ending (r : Family M x y h k B start trail) (ok : M.Valid x)
    (last : v ∈ ends B) : ¬ guards M x h B v :=
  r.away (by rw [← (r.layout ok).cover]; exact mem_union_right _ last)

theorem Family.transfer_closed (r : Family M x y h k B start trail) (ok : M.Valid x) :
    (M.exchange x y).Closed y h (guards M x h B) := by
  intro i hi
  rw [head,exchange_dest]
  by_cases hit : i ∈ touched B trail
  · have clear := r.away (mem_union_right _ (mem_image_of_mem M.src hit))
    exact iff_of_false (r.transferred ok hit) (fun e => clear ((r.guard ok i hi).mpr e))
  rw [r.kept hi hit]
  exact r.guard ok i hi

theorem Family.pack (r : Family M x y h k B start trail) (ok : M.Valid x) : Packed B := by
  have apart (a : Triple I G) (ha : a ∈ B) (b : Triple I G) (hb : b ∈ B) :
      a.2.1 ≠ b.2.2 := by
    intro eq
    exact r.ending ok (mem_image_of_mem _ hb) (eq ▸ partner_guard ha)
  intro a ha b hb ne
  exact ⟨fun eq => ne (r.labels ha hb eq),fun eq => ne (r.partners ha hb eq),
    apart _ ha _ hb,(apart _ hb _ ha).symm,fun eq => ne ((r.layout ok).last ha hb eq)⟩

end ModularGame.Virtual
