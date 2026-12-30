import ModularGame.Long.Attach

/-!
# Realizable proposals from the integral paths
-/
open Finset
noncomputable section
namespace ModularGame.Long.Routed
open Samples Matching Flow.Split

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {σ : Equiv.Perm G}
  {h : G} {X Y Z : Finset I} {U D : Finset G} {j F B C Q ℓ d : ℕ}
  {V : Multiset (Journey D σ)} {job : Idx V → Index U Q}
  {z : Draws ↥X U Q j}

def bundle (V : Multiset (Journey D σ)) (job : Idx V → Index U Q)
    (a : Copies x Y D ℓ (4*C)) (h : G) (z : Draws ↥X U Q j) :
    Series I G (Idx V) (↥X ⊕ G) ℓ :=
  let first i := h-(job i).1.val
  ⟨first,
    fun i => initialVisits σ (values x X) (first i) (z (job i)) ∪ trail (pathAt V i),
    base V,fun i => firstTags (first i) (z (job i)),
    fun i c => labels Subtype.val (z (job i)) ∪ a.pool c⟩

theorem association_line {z : Draws ↥X (M.vacant x) Q j} {job : Idx V → Index (M.vacant x) Q}
    (assoc : Association V (values x X) h z job)
    (b : Paths (available σ (values x X) h z) D (M.vacant x) F B C σ V)
    (a : Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (i : Idx V) (c : Fin ℓ) :
    let P := bundle V job a h z
    Line M x σ (P.start i) (P.base i) (P.need i c) (P.seen i) := by
  intro P
  have inside := path_mem V i
  have old := b.occupied _ inside
  have valid : endpoint σ (values x X) (h-(job i).1.val) j (z (job i)) ∉ M.vacant x := by
    rw [assoc.endAt i]
    exact fun hit => (pathAt V i).visits_start.ne' (old _ hit)
  have prior := packet (y:=values x X) (f:=Subtype.val) ext Subtype.val_injective
    (fun _ => rfl) Subset.rfl (assoc.valid i) valid
  rw [assoc.endAt i] at prior
  exact extend a c ext _ prior (b.short _ inside) (fun g e _ used =>
    disjoint_left.mp s.left (labels_sub _ used) (a.avail _ g e)) old

theorem inputs {z : Draws ↥X (M.vacant x) Q j} {job : Idx V → Index (M.vacant x) Q}
    (assoc : Association V (values x X) h z job)
    (b : Paths (available σ (values x X) h z) D (M.vacant x) F B C σ V)
    (a : Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ) :
    (bundle V job a h z).Inputs M x σ h (X ∪ Y) Z (entry x Z)
      (ticket X Z (fun _ : Unit => Y) j) := by
  refine ⟨s.ok,⟨?_,association_line assoc b a s ext,?_,?_,?_⟩,s.last,s.free,?_⟩
  · intro i
    rw [starts_eq]
    exact mem_image.mpr ⟨(job i).1.val,(job i).1.property,rfl⟩
  · intro i c
    exact union_subset_union (labels_sub _) (a.sub c)
  · intro i j dis
    exact (first_disjoint dis).1
  · intro i j dis c d ne
    have old := (first_disjoint dis).2
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨old,s.left.mono (labels_sub _) (a.sub d)⟩,
       disjoint_union_right.mpr ⟨s.left.symm.mono (a.sub c) (labels_sub _),a.separate ne⟩⟩
  intro i c v
  exact ⟨_,labels_sub (z (job i)),labels_size _ _,_,s.last.avail v,(),
    insert_subset_insert _ (union_subset_union Subset.rfl (a.sub c))⟩

theorem short (b : Paths (available σ (values x X) h z) D U F B C σ V)
    (a : Copies x Y D ℓ (4*C)) (job : Idx V → Index U Q)
    (i : Idx V) : ((bundle V job a h z).seen i).card + 1 ≤ j+4*C+2 := by
  apply Nat.add_le_add_right ((card_union_le _ _).trans
    ((Nat.add_le_add (visits_size _ _ _ _)
      ((trail_size _).trans (b.short _ (path_mem V i)))).trans (by omega)))

theorem small (V : Multiset (Journey D σ)) (job : Idx V → Index U Q)
    (a : Copies x Y D ℓ (4*C)) (h : G) (z : Draws ↥X U Q j)
    (i : Idx V) : ((bundle V job a h z).tags i).card + 1 ≤ j+4 :=
  (Nat.add_le_add_right (first_size _ _) 1).trans (by omega)

end ModularGame.Long.Routed
