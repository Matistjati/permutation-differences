import ModularGame.Vacancy
import ModularGame.Routes

/-!
# Walks from starts of a reflected graph

As for ordinary simultaneous walks, a visited old occurrence retains
its identifier and receives its new label from y. The starts are
initial vertices in the first reflection, so may be occupied.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G] {M : Matching I G}
  {x y : I → G} {h k t v : G} {L : List I}

theorem cover (walk : M.Route x y t L v) {S : Finset G}
    (moved : ∀ i ∈ L, (M.exchange x y).src i ∈ S) (last : v ∈ S) :
    t ∈ S ∧ ∀ i ∈ L, M.src i ∈ S := by
  induction walk with
  | done => exact ⟨last,by simp⟩
  | @link i t v L used step _ ih =>
    have e : (M.exchange x y).src i = t := by
      change M.dest x i - y i = t
      rw [← step,add_sub_cancel_right]
    obtain ⟨head,tail⟩ := ih (fun _ hi => moved _ (List.mem_cons_of_mem _ hi)) last
    refine ⟨e ▸ moved i List.mem_cons_self,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | rest
    · exact head
    · exact tail j rest

variable [DecidableEq G] [DecidableEq I] [Fintype G]
  {B : Finset (Triple I G)} {start : Triple I G → G} {trail : Triple I G → List I}
  {a b : Triple I G} {i : I}

def touched (B : Finset (Triple I G)) (trail : Triple I G → List I) :=
  B.biUnion (fun a => (trail a).toFinset)

def ends (B : Finset (Triple I G)) := B.image (fun a => a.2.2)

def vertices (M : Matching I G) (start : Triple I G → G) (trail : Triple I G → List I)
    (a : Triple I G) := insert (start a) ((trail a).toFinset.image M.src)

open scoped Classical
def marks (M : Matching I G) (x : I → G) (h : G) (V : Finset G) :=
  M.holes.filter (fun u => ∃ v ∈ V, M.Reaches x h u v)

def guards (M : Matching I G) (x : I → G) (h : G) (B : Finset (Triple I G)) (v : G) :=
  ∃ a ∈ B, M.Reaches x h a.2.1 v

structure Family (M : Matching I G) (x y : I → G) (h k : G)
    (B : Finset (Triple I G)) (start : Triple I G → G) (trail : Triple I G → List I) : Prop where
  old : ∀ i ∈ M.used, i ∉ touched B trail → y i = x i
  routes : ∀ a ∈ B, M.Route x y (start a) (trail a) a.2.2
  fresh : ∀ a ∈ B, a.1 ∉ M.used
  starts : B.image start ⊆ M.starts x h
  holes : ∀ a ∈ B, M.Free a.2.1
  avoid : ∀ a ∈ B, ∀ b ∈ B, a.2.1 ∉ marks M x h (vertices M start trail b)
  separate : Disjoint (B.image start) ((touched B trail).image M.src)
  first : Set.InjOn start ↑B
  partners : Set.InjOn (fun a => a.2.1) (↑B : Set (Triple I G))
  labels : Set.InjOn Prod.fst (↑B : Set (Triple I G))
  axis : ∀ a ∈ B, a.2.2 + y a.1 + a.2.1 = k

omit [DecidableEq I] in
theorem marks_card (ok : M.Valid x) (h : G) (V : Finset G) :
    (marks M x h V).card ≤ V.card := by
  have one (u : G) : ∃ v, u ∈ marks M x h V → v ∈ V ∧ M.Reaches x h u v := by
    by_cases mem : u ∈ marks M x h V
    · obtain ⟨v,hv,r⟩ := (mem_filter.mp mem).2
      exact ⟨v,fun _ => ⟨hv,r⟩⟩
    exact ⟨0,fun h => (mem h).elim⟩
  choose f hf using one
  apply card_le_card_of_injOn f (fun u hu => (hf u hu).1)
  intro u hu v hv eq
  have a := mem_holes.mp (mem_filter.mp hu).1
  have b := mem_holes.mp (mem_filter.mp hv).1
  exact (hf u hu).2.unique ok a b (eq.symm ▸ (hf v hv).2)

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
theorem mem_touched : i ∈ touched B trail ↔ ∃ a ∈ B, i ∈ trail a := by
  simp only [touched,mem_biUnion,List.mem_toFinset]

theorem Family.sub (r : Family M x y h k B start trail) : touched B trail ⊆ M.used := by
  intro i hi
  obtain ⟨a,ha,mem⟩ := mem_touched.mp hi
  exact (r.routes a ha).used i mem

theorem Family.guard (r : Family M x y h k B start trail) (ok : M.Valid x) :
    M.Closed x h (guards M x h B) := by
  intro i hi
  exact ⟨fun ⟨a,ha,e⟩ => ⟨a,ha,(reaches_iff ok (r.holes a ha) hi).mp e⟩,
    fun ⟨a,ha,e⟩ => ⟨a,ha,(reaches_iff ok (r.holes a ha) hi).mpr e⟩⟩

theorem Family.clear (r : Family M x y h k B start trail) (hb : b ∈ B)
    (hv : v ∈ vertices M start trail b) : ¬ guards M x h B v := by
  rintro ⟨a,ha,reach⟩
  exact r.avoid a ha b hb (mem_filter.mpr ⟨mem_holes.mpr (r.holes a ha),v,hv,reach⟩)

theorem Family.away (r : Family M x y h k B start trail)
    (hv : v ∈ B.image start ∪ (touched B trail).image M.src) :
    ¬ guards M x h B v := by
  rcases mem_union.mp hv with fromStart | fromStep
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp fromStart
    exact r.clear hb (mem_insert_self _ _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp fromStep
  obtain ⟨b,hb,hit⟩ := mem_touched.mp hi
  exact r.clear hb (mem_insert_of_mem (mem_image_of_mem _ (List.mem_toFinset.mpr hit)))

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem partner_guard (ha : a ∈ B) : guards M x h B a.2.1 := ⟨a,ha,reaches_self⟩

end ModularGame.Virtual
