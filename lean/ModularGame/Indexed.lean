import ModularGame.ShortPaths

/-!
# Indexing a multiset of paths

The path indices distinguish repeated flow units. Equal terminal
destinations are allowed up to the exit cap. Conflicts are ordered
pairs of distinct indices sharing any visited destination.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {G : Type*} {T : Finset G} {σ : Equiv.Perm G}
  {P : Multiset (Journey T σ)} {R B C : ℕ}

abbrev Idx (P : Multiset (Journey T σ)) := Fin P.toList.length

def pathAt (P : Multiset (Journey T σ)) (i : Idx P) := P.toList.get i

theorem path_mem (P : Multiset (Journey T σ)) (i : Idx P) : pathAt P i ∈ P :=
  Multiset.mem_toList.mp (List.get_mem _ _)

@[simp] theorem index_count (P : Multiset (Journey T σ)) :
    Fintype.card (Idx P) = P.card := by unfold Idx; rw [Fintype.card_fin,Multiset.length_toList]

theorem path_sum (P : Multiset (Journey T σ)) (f : Journey T σ → ℕ) :
    ∑ i : Idx P, f (pathAt P i) = (P.map f).sum := by
  calc
    _ = (List.ofFn (f ∘ P.toList.get)).sum := (List.sum_ofFn).symm
    _ = (P.toList.map f).sum := by rw [← List.map_ofFn,List.ofFn_get]
    _ = _ := by rw [← Multiset.sum_coe,← Multiset.map_coe,Multiset.coe_toList]

variable [AddCommGroup G] [DecidableEq G] [Fintype G]
  {D H : Finset G}

def base (P : Multiset (Journey T σ)) (i : Idx P) := σ.symm (pathAt P i).finish

def through (P : Multiset (Journey T σ)) (q : G) :=
  univ.filter (fun i : Idx P => 0 < (pathAt P i).visits q)

def conflicts (P : Multiset (Journey T σ)) :=
  univ.biUnion (fun q => (through P q).offDiag)

omit [Fintype G] in
theorem starts_card (P : Multiset (Journey T σ)) (q : G) :
    (univ.filter (fun i : Idx P => (pathAt P i).start = q)).card = starts P q := by
  simpa only [delta,sum_boole,Nat.cast_id,starts] using
    path_sum P (fun w => delta w.start q)

omit [Fintype G] [AddCommGroup G] in
theorem base_card (P : Multiset (Journey T σ)) (v : G) :
    (univ.filter (fun i : Idx P => base P i = v)).card = ends P (σ v) := by
  have e (i : Idx P) : base P i = v ↔ (pathAt P i).finish = σ v :=
    σ.symm_apply_eq
  simp only [e]
  simpa only [delta,sum_boole,Nat.cast_id,ends] using
    path_sum P (fun w => delta w.finish (σ v))

omit [Fintype G] in
theorem through_le (P : Multiset (Journey T σ)) (v : G) :
    (through P v).card ≤ visits P v := by
  change _ ≤ (P.map (fun w => w.visits v)).sum
  rw [← path_sum]
  have e : (through P v).card =
      ∑ i : Idx P, if 0 < (pathAt P i).visits v then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]; rfl
  rw [e]
  apply sum_le_sum
  intro i _
  split <;> omega

theorem Short.conflicts_le (short : Short H D T R B C σ P) :
    (conflicts P).card ≤ target H D R * C^2 := by
  apply card_biUnion_le.trans
  apply le_trans _ short.squared
  apply sum_le_sum
  intro q _
  rw [offDiag_card,sq]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (through_le P q) (through_le P q))

theorem conflicts_ne (P : Multiset (Journey T σ)) (e : Idx P × Idx P)
    (he : e ∈ conflicts P) : e.1 ≠ e.2 := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp he
  exact (mem_offDiag.mp h).2.2

theorem conflicts_symm (P : Multiset (Journey T σ)) (i j : Idx P)
    (hit : (i,j) ∈ conflicts P) : (j,i) ∈ conflicts P := by
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp hit
  obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp h
  exact mem_biUnion.mpr ⟨q,hq,mem_offDiag.mpr ⟨hj,hi,ne.symm⟩⟩

end ModularGame.Flow.Split
