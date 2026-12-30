import ModularGame.Mixing

/-!
# Owners of destinations after a reversal

A record is the optional source using a destination. To change it,
the path of the reversal must go through the reflected destination.
For a fixed reflection, at most one reversal can do this.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching Mixing

variable {G I : Type*} [AddCommGroup G]
  {M : Matching I G} {x : I → G} {v d t h s : G}

def Uses (M : Matching I G) (x : I → G) (v d : G) :=
  ∃ i ∈ M.used, M.src i = v ∧ M.dest x i = d

open scoped Classical in
def owner (M : Matching I G) (x : I → G) (d : G) : Option G :=
  if used : ∃ v, Uses M x v d then some used.choose else none

theorem owner_eq (ok : M.Valid x) : owner M x d = some v ↔ Uses M x v d := by
  unfold owner
  split
  next used =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact used.choose_spec
    · rintro ⟨i,hi,e,hv⟩
      obtain ⟨j,hj,b,hb⟩ := used.choose_spec
      have eq := ok.right hj hi (hb.trans hv.symm)
      exact b.symm.trans ((congrArg M.src eq).trans e)
  next unused => exact ⟨fun h => by contradiction,fun h => (unused ⟨_,h⟩).elim⟩

theorem Uses.unique (ok : M.Valid x) {d' : G} (one : Uses M x v d) (two : Uses M x v d') :
    d = d' := by
  obtain ⟨i,hi,vi,e⟩ := one
  obtain ⟨j,hj,vj,f⟩ := two
  exact e.symm.trans ((congrArg (M.dest x) (ok.left hi hj (vi.trans vj.symm))).trans f)

theorem owner_kept (ok : M.Valid x) (hs : M.Free s)
    (miss : ¬ M.Reaches x h s (h-d)) :
    owner (M.flip x h s) x d = owner M x d := by
  ext v
  rw [owner_eq (flip_valid ok hs),owner_eq ok]
  constructor
  · rintro ⟨i,hi,a,b⟩
    have away : ¬ M.Reaches x h s (M.src i) := by
      intro hit
      apply miss
      rw [← b]
      change M.Reaches x h s ((M.flip x h s).head x h i)
      rwa [(flip_of_hit hit).2]
    rw [(flip_of_miss away).1] at a
    rw [dest,(flip_of_miss away).1] at b
    exact ⟨i,hi,a,b⟩
  · rintro ⟨i,hi,a,b⟩
    have away : ¬ M.Reaches x h s (M.src i) := by
      intro hit
      apply miss
      rw [← b]
      exact (reaches_iff ok hs hi).mp hit
    exact ⟨i,hi,(flip_of_miss away).1.trans a,by rw [dest,(flip_of_miss away).1]; exact b⟩

variable [Fintype G] [DecidableEq G] {P : Finset G}

def choices (P : Finset G) := (univ : Finset G) ×ˢ P

omit [AddCommGroup G] [DecidableEq G] in
theorem choice_count (P : Finset G) : (choices P).card = Fintype.card G*P.card := by
  rw [choices,card_product,card_univ]

omit [AddCommGroup G] in
theorem choice_subset (sub : P ⊆ M.holes) : choices P ⊆ events M :=
  product_subset_product Subset.rfl sub

theorem stability (ok : M.Valid x) (sub : P ⊆ M.holes) (d : G) :
    ((choices P).filter (fun p => owner (swap M x p) x d ≠ owner M x d)).card ≤
      Fintype.card G := by
  rw [← card_univ]
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  rintro ⟨h,s⟩ hp ⟨h',s'⟩ hq eq
  change h = h' at eq
  subst h'
  obtain ⟨mem,ne⟩ := mem_filter.mp hp
  obtain ⟨mem',ne'⟩ := mem_filter.mp hq
  have hs := mem_holes.mp (sub (mem_product.mp mem).2)
  have ht := mem_holes.mp (sub (mem_product.mp mem').2)
  have one : M.Reaches x h s (h-d) := by
    by_contra miss
    exact ne (owner_kept ok hs miss)
  have two : M.Reaches x h s' (h-d) := by
    by_contra miss
    exact ne' (owner_kept ok ht miss)
  exact Prod.ext rfl (one.unique ok hs ht two)

end ModularGame.Many
