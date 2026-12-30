import ModularGame.Batch

/-!
# Simultaneous walks

Keep the old occurrence identifiers for the slots at which an old label
is replaced. The new label function is y. All exchanges except the final
insertions preserve the set of occupied destinations. The endpoints they
free are exactly the holes needed for an ordinary common-reflection batch.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {I G : Type*} [AddCommGroup G]
  {M : Matching I G} {x y : I → G} {v t h : G} {L : List I}

/-- The list contains the old indices of the occupied destinations.
Each link places the new label at the current vertex and moves to
the old source of the destination just encountered. -/
inductive Route (M : Matching I G) (x y : I → G) : G → List I → G → Prop
  | done (t : G) : Route M x y t [] t
  | link {i : I} {t v : G} {L : List I} (used : i ∈ M.used)
      (step : t + y i = M.dest x i) (rest : Route M x y (M.src i) L v) :
      Route M x y t (i :: L) v

def exchange (M : Matching I G) (x y : I → G) : Matching I G :=
  ⟨M.used, fun i => M.dest x i - y i⟩

@[simp] theorem exchange_used (M : Matching I G) (x y : I → G) :
    (M.exchange x y).used = M.used := rfl

@[simp] theorem exchange_dest (M : Matching I G) (x y : I → G) (i : I) :
    (M.exchange x y).dest y i = M.dest x i := sub_add_cancel _ _

theorem Route.used (walk : M.Route x y t L v) : ∀ i ∈ L, i ∈ M.used := by
  induction walk with
  | done => simp
  | link used _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact used
    · exact ih i old

/-- Each visited vertex is either an exchanged source or the endpoint. -/
theorem Route.cover (walk : M.Route x y t L v) {S : Finset G}
    (old : ∀ i ∈ M.used, (M.exchange x y).src i ∈ S) (last : v ∈ S) :
    t ∈ S ∧ ∀ i ∈ L, M.src i ∈ S := by
  induction walk with
  | done => exact ⟨last,by simp⟩
  | @link i t v L used step _ ih =>
    have e : (M.exchange x y).src i = t := by
      change M.dest x i - y i = t
      rw [← step,add_sub_cancel_right]
    obtain ⟨head,tail⟩ := ih last
    refine ⟨e ▸ old i used,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | rest
    · exact head
    · exact tail j rest

variable [DecidableEq G] {B : Finset (Triple I G)}
  {start : Triple I G → G} {trail : Triple I G → List I}

/-- In a triple (i,u,p) the occurrence i is new, u is the partner hole,
and p is the last source of the walk. Thus p+y i is the endpoint label
used for selecting a common reflection. -/
structure Routing (M : Matching I G) (x y : I → G) (h : G)
    (B : Finset (Triple I G)) (start : Triple I G → G) (trail : Triple I G → List I) : Prop where
  old : ∀ i ∈ M.used, (∀ a ∈ B, i ∉ trail a) → y i = x i
  routes : ∀ a ∈ B, M.Route x y (start a) (trail a) a.2.2
  fresh : ∀ a ∈ B, a.1 ∉ M.used
  holes : ∀ a ∈ B, M.Free (start a) ∧ M.Free a.2.1
  separate : ∀ a ∈ B, ∀ b ∈ B, a.2.1 ≠ start b
  first : Set.InjOn start ↑B
  partners : Set.InjOn (fun a => a.2.1) (↑B : Set (Triple I G))
  labels : Set.InjOn Prod.fst (↑B : Set (Triple I G))
  axis : ∀ a ∈ B, a.2.2 + y a.1 + a.2.1 = h

def sources (M : Matching I G) := M.used.image M.src

omit [AddCommGroup G] in
theorem mem_sources {s : G} : s ∉ M.sources ↔ M.Free s := by
  simp [sources,Free]

theorem Routing.rearrange (routes : M.Routing x y h B start trail) (ok : M.Valid x) :
    let N := M.exchange x y
    let ends := B.image (fun a => a.2.2)
    N.Valid y ∧ N.sources ∪ ends = M.sources ∪ B.image start ∧
      Disjoint N.sources ends ∧ Set.InjOn (fun a => a.2.2) (↑B : Set (Triple I G)) := by
  intro N ends
  have separate : Disjoint M.sources (B.image start) := by
    apply disjoint_left.mpr
    intro s hs hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_sources.mpr (routes.holes a ha).1 hs
  have fresh (i : I) (hi : i ∈ M.used) : N.src i ∈ N.sources ∪ ends :=
    mem_union_left _ (mem_image_of_mem _ hi)
  have covers (a : Triple I G) (ha : a ∈ B) :
      start a ∈ N.sources ∪ ends ∧ ∀ i ∈ trail a, M.src i ∈ N.sources ∪ ends :=
    (routes.routes a ha).cover fresh (mem_union_right _ (mem_image_of_mem _ ha))
  have sub : M.sources ∪ B.image start ⊆ N.sources ∪ ends := by
    intro s hs
    rcases mem_union.mp hs with old | new
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp old
      by_cases exists_visit : ∃ a ∈ B, i ∈ trail a
      · obtain ⟨a,ha,visit⟩ := exists_visit
        exact (covers a ha).2 i visit
      · have val := routes.old i hi (by push Not at exists_visit; exact exists_visit)
        have eq : N.src i = M.src i := by
          change M.src i + x i - y i = M.src i
          rw [val,add_sub_cancel_right]
        exact eq ▸ fresh i hi
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp new
      exact (covers a ha).1
  have size := card_le_card sub
  have init : M.sources.card = M.used.card := card_image_iff.mpr ok.left
  have final : N.sources.card ≤ M.used.card := card_image_le
  have ending : ends.card ≤ B.card := card_image_le
  have union := card_union_le N.sources ends
  rw [card_union_of_disjoint separate,init,card_image_iff.mpr routes.first] at size
  have eqn : N.sources.card = N.used.card := by
    change N.sources.card = M.used.card
    omega
  have eqe : ends.card = B.card := by omega
  have eq : N.sources ∪ ends = M.sources ∪ B.image start := by
    symm
    apply eq_of_subset_of_card_le sub
    rw [card_union_of_disjoint separate,init,card_image_iff.mpr routes.first]
    omega
  refine ⟨⟨card_image_iff.mp eqn, ?_⟩,eq,?_,card_image_iff.mp eqe⟩
  · intro i hi j hj he
    change (M.exchange x y).dest y i = (M.exchange x y).dest y j at he
    rw [exchange_dest, exchange_dest] at he
    exact ok.right hi hj he
  · apply card_union_eq_card_add_card.mp
    omega

theorem Routing.ready (routes : M.Routing x y h B start trail) (ok : M.Valid x) :
    Packed B ∧ ∀ a ∈ B, (M.exchange x y).Ready y h a := by
  obtain ⟨_,eq,dis,distinct⟩ := routes.rearrange ok
  have clear (a : Triple I G) (ha : a ∈ B) :
      a.2.1 ∉ (M.exchange x y).sources ∪ B.image (fun b => b.2.2) := by
    rw [eq]
    intro bad
    rcases mem_union.mp bad with old | new
    · exact mem_sources.mpr (routes.holes a ha).2 old
    · obtain ⟨b,hb,e⟩ := mem_image.mp new
      exact routes.separate a ha b hb e.symm
  have apart (a : Triple I G) (ha : a ∈ B) (b : Triple I G) (hb : b ∈ B) :
      a.2.1 ≠ b.2.2 := fun e => clear a ha
    (mem_union_right _ (mem_image.mpr ⟨b,hb,e.symm⟩))
  constructor
  · intro a ha b hb ne
    exact ⟨fun e => ne (routes.labels ha hb e), fun e => ne (routes.partners ha hb e),
      apart a ha b hb, (apart b hb a ha).symm, fun e => ne (distinct ha hb e)⟩
  · intro a ha
    refine ⟨routes.fresh a ha, mem_sources.mp (fun e => clear a ha (mem_union_left _ e)),
      mem_sources.mp ?_, apart a ha a ha, ?_⟩
    · exact fun e => disjoint_left.mp dis e (mem_image_of_mem _ ha)
    · rw [← routes.axis a ha]
      abel

variable [DecidableEq I] [Fintype G]

/-- Simultaneous walks, reduced to one batch of ordinary insertions.
The exchanged indices keep their destinations until the batch starts.
The labels on the final matching are prescribed by y. -/
theorem Routing.simultaneous (routes : M.Routing x y h B start trail) (ok : M.Valid x) :
    ∃ (N : Matching I G) (c : ℕ),
      (M.exchange x y).Valid y ∧ Exec y (M.exchange x y) N c ∧
      N.Valid y ∧ N.used = M.used ∪ indices B ∧ N.used.card = M.used.card + B.card ∧
      c ≤ M.used.card := by
  have valid := (routes.rearrange ok).1
  obtain ⟨pack,ready⟩ := routes.ready ok
  have run := batch_exec valid B.toList B.nodup_toList
    (by simpa using pack) (by simpa using ready)
  rw [toList_toFinset] at run
  obtain ⟨exe, used, _⟩ := run
  have dis : Disjoint M.used (indices B) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact routes.fresh a ha hi
  refine ⟨_,_,valid,exe,exe.valid valid,used,?_,batchWork_le valid pack ready⟩
  rw [used,exchange_used,card_union_of_disjoint dis,pack.card_indices]

omit [Fintype G] [DecidableEq G] in
theorem Routing.trail_work (routes : M.Routing x y h B start trail)
    (simple : ∀ a ∈ B, (trail a).Nodup)
    (disjoint : (↑B : Set (Triple I G)).PairwiseDisjoint (fun a => (trail a).toFinset)) :
    ∑ a ∈ B, (trail a).length ≤ M.used.card := by
  have eq : ∑ a ∈ B, (trail a).length = ∑ a ∈ B, (trail a).toFinset.card :=
    sum_congr rfl fun a ha => (List.toFinset_card_of_nodup (simple a ha)).symm
  rw [eq,← card_biUnion disjoint]
  apply card_le_card
  intro i hi
  obtain ⟨a,ha,e⟩ := mem_biUnion.mp hi
  exact (routes.routes a ha).used i (List.mem_toFinset.mp e)

end ModularGame.Matching
