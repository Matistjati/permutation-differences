import ModularGame.VirtualLayout

/-!
# Postponing the first arc of each nonempty walk

Install all other transfers. Before opening the starts, the resulting
partial matching is valid, has a free last vertex on each nonempty
walk, and still has the original protected holes.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype G]
  {M : Matching I G} {x y : I → G} {h k v : G}
  {B : Finset (Triple I G)} {start : Triple I G → G} {trail : Triple I G → List I}
  {a b : Triple I G} {i j : I}

def postponed (M : Matching I G) (x y : I → G) (B : Finset (Triple I G))
    (start : Triple I G → G) (trail : Triple I G → List I) :=
  (touched B trail).filter (fun i => (M.exchange x y).src i ∈ B.image start)

def cut (M : Matching I G) (x y : I → G) (B : Finset (Triple I G))
    (start : Triple I G → G) (trail : Triple I G → List I) : Matching I G :=
  ⟨M.used \ postponed M x y B start trail,(M.exchange x y).src⟩

omit [Fintype G] in
theorem cut_mem : i ∈ (cut M x y B start trail).used ↔
    i ∈ M.used ∧ i ∉ postponed M x y B start trail := mem_sdiff

omit [Fintype G] in
theorem cut_dest (i : I) : (cut M x y B start trail).dest y i = M.dest x i :=
  exchange_dest M x y i

namespace Family

theorem internal (r : Family M x y h k B start trail) (ok : M.Valid x)
    (hi : i ∈ (cut M x y B start trail).used) (hit : i ∈ touched B trail) :
    (M.exchange x y).src i ∈ (touched B trail).image M.src := by
  have mem : (M.exchange x y).src i ∈ B.image start ∪ (touched B trail).image M.src := by
    rw [← (r.layout ok).cover]
    exact mem_union_left _ (mem_image_of_mem _ hit)
  exact (mem_union.mp mem).resolve_left (fun h => (cut_mem.mp hi).2 (mem_filter.mpr ⟨hit,h⟩))

theorem untouched (r : Family M x y h k B start trail) (ok : M.Valid x)
    (hi : i ∈ M.used) (out : i ∉ touched B trail) :
    (M.exchange x y).src i ∉ (touched B trail).image M.src := by
  rw [r.kept hi out]
  intro mem
  obtain ⟨j,hj,eq⟩ := mem_image.mp mem
  exact out ((ok.left (r.sub hj) hi eq) ▸ hj)

theorem cut_valid (r : Family M x y h k B start trail) (ok : M.Valid x) :
    (cut M x y B start trail).Valid y := by
  constructor
  · intro i hi j hj eq
    change (M.exchange x y).src i = (M.exchange x y).src j at eq
    have old := (cut_mem.mp hi).1
    have old' := (cut_mem.mp hj).1
    by_cases pi : i ∈ touched B trail <;> by_cases pj : j ∈ touched B trail
    · exact (r.layout ok).inj pi pj eq
    · exact (r.untouched ok old' pj (eq ▸ r.internal ok hi pi)).elim
    · exact (r.untouched ok old pi (eq.symm ▸ r.internal ok hj pj)).elim
    rw [r.kept old pi,r.kept old' pj] at eq
    exact ok.left old old' eq
  · intro i hi j hj eq
    rw [cut_dest,cut_dest] at eq
    exact ok.right (cut_mem.mp hi).1 (cut_mem.mp hj).1 eq

theorem cut_closed (r : Family M x y h k B start trail) (ok : M.Valid x) :
    (cut M x y B start trail).Closed y h (guards M x h B) :=
  fun i hi => r.transfer_closed ok i (cut_mem.mp hi).1

theorem cut_hole (r : Family M x y h k B start trail) (ok : M.Valid x)
    (ha : a ∈ B) : (cut M x y B start trail).Free a.2.1 := by
  intro i hi eq
  change (M.exchange x y).src i = _ at eq
  by_cases hit : i ∈ touched B trail
  · exact r.transferred ok hit (eq.symm ▸ partner_guard ha)
  rw [r.kept (cut_mem.mp hi).1 hit] at eq
  exact r.holes _ ha _ (cut_mem.mp hi).1 eq

theorem cut_terminal (r : Family M x y h k B start trail) (ok : M.Valid x)
    (hv : v ∈ ends B) (out : v ∉ B.image start) : (cut M x y B start trail).Free v := by
  have mem : v ∈ (touched B trail).image M.src :=
    (mem_union.mp (show v ∈ B.image start ∪ (touched B trail).image M.src by
      rw [← (r.layout ok).cover]; exact mem_union_right _ hv)).resolve_left out
  intro i hi eq
  change (M.exchange x y).src i = v at eq
  by_cases hit : i ∈ touched B trail
  · exact disjoint_left.mp (r.layout ok).apart (mem_image_of_mem _ hit) (eq.symm ▸ hv)
  exact r.untouched ok (cut_mem.mp hi).1 hit (eq.symm ▸ mem)

theorem cut_starts (r : Family M x y h k B start trail) :
    B.image start ⊆ (cut M x y B start trail).starts y h := by
  intro v hv
  apply mem_starts.mpr
  intro i hi eq
  rw [head,cut_dest] at eq
  exact mem_starts.mp (r.starts hv) i (cut_mem.mp hi).1 eq

theorem cut_clear (r : Family M x y h k B start trail) (ok : M.Valid x)
    (hi : i ∈ postponed M x y B start trail) :
    M.head x h i ∈ (cut M x y B start trail).starts y h ∧ M.head x h i ∉ B.image start := by
  have old := r.sub (mem_filter.mp hi).1
  refine ⟨mem_starts.mpr ?_,fun hit => mem_starts.mp (r.starts hit) _ old rfl⟩
  intro j hj eq
  rw [head,cut_dest] at eq
  exact (cut_mem.mp hj).2 ((ok.head_inj h (cut_mem.mp hj).1 old eq).symm ▸ hi)

theorem opened (r : Family M x y h k B start trail) (ok : M.Valid x) :
    ∃ N c, Opened (cut M x y B start trail) N y h (B.image start) (guards M x h B) c :=
  open_starts (r.cut_valid ok) (r.cut_closed ok) r.cut_starts
    (fun _ hv => r.away (mem_union_left _ hv))

end Family
end ModularGame.Virtual
