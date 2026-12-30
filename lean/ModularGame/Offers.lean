import ModularGame.TwoReflections
import ModularGame.Gain

/-!
# Proposals with explicit occurrence identifiers

Each old slot on the walk has a distinct replacement occurrence.
One extra label is reserved for the final insertion. The candidate
retains a list of the touched slots in their order of use.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

structure Offer (I G : Type*) where
  start : G
  steps : List I
  last : G
  final : I
  take : I → I

variable {G I : Type*} [AddCommGroup G]
  {M : Matching I G} {x y z : I → G} {h k t v w u : G} {L : List I}
  {i : I} {o : Offer I G}

theorem reassign_route (r : M.Route x y t L v) (eq : ∀ i ∈ L, z i = y i) :
    M.Route x z t L v := by
  induction r with
  | done => exact .done _
  | link used step _ ih =>
    exact .link used (by rw [eq _ List.mem_cons_self,step])
      (ih fun _ hi => eq _ (List.mem_cons_of_mem _ hi))

variable [DecidableEq G] [DecidableEq I] [Fintype G]
  {S : Finset G} {X : Finset I} {p : G → Offer I G}

def Offer.sites (M : Matching I G) (o : Offer I G) :=
  insert o.start (o.steps.toFinset.image M.src)

def Offer.labels (o : Offer I G) := insert o.final (o.steps.toFinset.image o.take)

structure Offer.Valid (M : Matching I G) (x : I → G) (h : G) (X : Finset I)
    (w : G) (o : Offer I G) : Prop where
  walk : M.Route x (x ∘ o.take) o.start o.steps o.last
  initial : o.start ∈ M.starts x h
  clear : o.start ∉ o.steps.toFinset.image M.src
  simple : o.steps.Nodup
  fresh : o.labels ⊆ X
  inj : Set.InjOn o.take ↑o.steps.toFinset
  unused : o.final ∉ o.steps.toFinset.image o.take
  finish : o.last + x o.final = w

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem Offer.take_mem (o : Offer I G) (mem : i ∈ o.steps) : o.take i ∈ o.labels :=
  mem_insert_of_mem (mem_image_of_mem _ (List.mem_toFinset.mpr mem))

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem Offer.final_mem (o : Offer I G) : o.final ∈ o.labels := mem_insert_self _ _

omit [Fintype G] [AddCommGroup G] in
theorem Offer.site_mem (o : Offer I G) (M : Matching I G) (mem : i ∈ o.steps) :
    M.src i ∈ o.sites M :=
  mem_insert_of_mem (mem_image_of_mem _ (List.mem_toFinset.mpr mem))

omit [Fintype G] [AddCommGroup G] in
theorem Offer.start_mem (o : Offer I G) (M : Matching I G) : o.start ∈ o.sites M :=
  mem_insert_self _ _

omit [Fintype G] [AddCommGroup G] in
theorem Offer.sites_size (o : Offer I G) (M : Matching I G) :
    (o.sites M).card ≤ o.steps.length+1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (List.toFinset_card_le _)) _

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem Offer.labels_size (o : Offer I G) :
    o.labels.card ≤ o.steps.length+1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (List.toFinset_card_le _)) _

def Offer.marked (M : Matching I G) (x : I → G) (h : G) (o : Offer I G) :=
  marks M x h (o.sites M)

structure Chosen (M : Matching I G) (x : I → G) (h k : G) (X : Finset I)
    (p : G → Offer I G) (S : Finset G) : Prop where
  dis : Disjoint M.used X
  ready : ∀ w ∈ S, (p w).Valid M x h X w
  apart : (↑S : Set G).PairwiseDisjoint (fun w => (p w).sites M)
  distinct : (↑S : Set G).PairwiseDisjoint (fun w => (p w).labels)
  holes : ∀ w ∈ S, M.Free (k-w)
  avoid : ∀ u ∈ S, ∀ w ∈ S, k-u ∉ (p w).marked M x h

def usedSlots (p : G → Offer I G) (S : Finset G) :=
  S.biUnion (fun w => (p w).steps.toFinset)

def closing (p : G → Offer I G) (S : Finset G) := S.image (fun w => (p w).final)

open scoped Classical in
def assign (p : G → Offer I G) (S : Finset G) (i : I) :=
  if mem : ∃ w ∈ S, i ∈ (p w).steps then (p mem.choose).take i else i

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem mem_usedSlots : i ∈ usedSlots p S ↔ ∃ w ∈ S, i ∈ (p w).steps := by
  simp only [usedSlots,mem_biUnion,List.mem_toFinset]

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem assign_off (out : i ∉ usedSlots p S) : assign p S i = i := by
  rw [assign,dite_eq_right (mt mem_usedSlots.mpr out)]

theorem Chosen.index (a : Chosen M x h k X p S) (hu : u ∈ S) (hw : w ∈ S)
    (left : i ∈ (p u).labels) (right : i ∈ (p w).labels) : u = w := by
  by_contra ne
  exact disjoint_left.mp (a.distinct hu hw ne) left right

theorem Chosen.vertex (a : Chosen M x h k X p S) (hu : u ∈ S) (hw : w ∈ S)
    (left : v ∈ (p u).sites M) (right : v ∈ (p w).sites M) : u = w := by
  by_contra ne
  exact disjoint_left.mp (a.apart hu hw ne) left right

theorem Chosen.owner (a : Chosen M x h k X p S) (hw : w ∈ S)
    (mem : i ∈ (p w).steps) : assign p S i = (p w).take i := by
  have some : ∃ u ∈ S, i ∈ (p u).steps := ⟨w,hw,mem⟩
  have eq := a.vertex some.choose_spec.1 hw ((p _).site_mem M some.choose_spec.2)
    ((p w).site_mem M mem)
  rw [assign,dite_eq_left some,eq]

theorem Chosen.sub (a : Chosen M x h k X p S) : usedSlots p S ⊆ M.used := by
  intro i hi
  obtain ⟨w,hw,mem⟩ := mem_usedSlots.mp hi
  exact (a.ready w hw).walk.used i mem

theorem Chosen.final (a : Chosen M x h k X p S) (hw : w ∈ S) :
    (p w).final ∉ M.used := fun mem =>
  disjoint_left.mp a.dis mem ((a.ready w hw).fresh (p w).final_mem)

theorem Chosen.replaced (a : Chosen M x h k X p S) (mem : i ∈ usedSlots p S) :
    assign p S i ∈ X := by
  obtain ⟨w,hw,hit⟩ := mem_usedSlots.mp mem
  rw [a.owner hw hit]
  exact (a.ready w hw).fresh ((p w).take_mem hit)

end ModularGame.Virtual
