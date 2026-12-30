import ModularGame.Blocking.Locality

/-!
# Number of arc slots inspected in one phase

Each generator contributes one outgoing and one reverse transition
at every destination. No enumeration of all group elements is needed
between phases. This bound also applies at a truncated search.
-/
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f : Arc G → ℕ} {k : ℕ} {q g : G}

namespace Data

def fan (N : Data G) (q : G) :=
  insert (bwd (feed q)) (insert (fwd (gate q)) (insert (bwd (gate q)) (insert (fwd (drain q))
    ((N.D.image fun g => fwd (link q g)) ∪
      (N.D.image fun g => bwd (link (N.σ (q-g)) g))))))

def table (N : Data G) (U : Finset G) :=
  (N.supply.image (fun q => fwd (feed q))) ∪ U.biUnion N.fan

def explored (N : Data G) (f : Arc G → ℕ) :=
  univ.filter (fun d => N.stored d ∧ N.expanded f (N.fromV d))

def phaseCap (N : Data G) := N.F + N.F*(2+N.D.card)*(2*N.D.card+4)

def allCap (N : Data G) := Fintype.card G*(2*N.D.card+5)

theorem fan_count (N : Data G) (q : G) : (N.fan q).card ≤ 2*N.D.card+4 := by
  let A := N.D.image fun g => fwd (link q g)
  let B := N.D.image fun g => bwd (link (N.σ (q-g)) g)
  have size : (A ∪ B).card ≤ 2*N.D.card :=
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)).trans
      (le_of_eq (two_mul _).symm)
  have add (U : Finset (Dart G)) (a : Dart G) {c : ℕ} (le : U.card ≤ c) :
      (insert a U).card ≤ c+1 := (card_insert_le _ _).trans (by omega)
  exact add _ _ (add _ _ (add _ _ (add _ _ size)))

theorem table_count (N : Data G) (U : Finset G) :
    (N.table U).card ≤ N.supply.card+U.card*(2*N.D.card+4) := by
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun q _ => N.fan_count q))

theorem storage (N : Data G) : (N.table univ).card ≤ N.allCap := by
  apply (N.table_count _).trans
  rw [card_univ]
  unfold allCap
  linarith only [card_le_univ N.supply]

omit [AddCommGroup G] in
theorem stored_link (h : 0 < N.cap (link q g)) : g ∈ N.D := by
  by_contra off
  simp [cap,Long.caps,link,off] at h

theorem table_fan {d : Dart G} {U : Finset G} (hq : q ∈ U) (hd : d ∈ N.fan q) :
    d ∈ N.table U :=
  mem_union_right _ (mem_biUnion.mpr ⟨q,hq,hd⟩)

end Data

theorem Sound.local_table (h : Sound N k f) : N.explored f ⊆ N.table (N.zone f) := by
  rintro ⟨b,e⟩ mem
  obtain ⟨_,⟨ne,pos⟩,visit⟩ := mem_filter.mp mem
  cases b <;> rcases e with _|v|v|v|⟨v,g⟩
  · exact (ne rfl).elim
  · exact Data.table_fan (h.input (q:=v) visit) (mem_insert_self _ _)
  · exact Data.table_fan (h.output (q:=v) visit)
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  · exact (lt_irrefl (N.distance f) visit).elim
  · have hg := Data.stored_link (N:=N) (q:=v) (g:=g) pos
    refine Data.table_fan (h.input (q:=N.σ.symm v+g) visit)
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨g,hg,?_⟩))))))
    simp [bwd,link]
  · exact (ne rfl).elim
  · have hv : v ∈ N.supply := mem_filter.mpr ⟨mem_univ _,pos⟩
    exact mem_union_left _ (mem_image.mpr ⟨v,hv,rfl⟩)
  · exact Data.table_fan (h.input (q:=v) visit)
      (mem_insert_of_mem (mem_insert_self _ _))
  · exact Data.table_fan (h.output (q:=v) visit)
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
  · have hg := Data.stored_link (N:=N) (q:=v) (g:=g) pos
    exact Data.table_fan (h.output (q:=v) visit)
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨g,hg,rfl⟩))))))

theorem Sound.local_bound (h : Sound N k f) : (N.explored f).card ≤ N.phaseCap :=
  ((card_le_card h.local_table).trans (N.table_count _)).trans
    (Nat.add_le_add N.reserve (Nat.mul_le_mul_right _ h.volume_zone))

end ModularGame.Blocking
