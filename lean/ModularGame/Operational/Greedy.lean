import ModularGame.Long.Order

/-!
# Scanning a whole randomly ordered set of vertices

A permutation acts on a fixed enumeration. The scan inspects a
vertex only against previously accepted vertices. For the proof,
the first k positions give a uniform k-subset, for every k.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Endpoints

variable {G : Type*} [DecidableEq G] {A : Finset G}

def greedy (C : Finset (G×G)) : List G → Finset G
  | [] => ∅
  | a :: xs =>
    let S := greedy C xs
    if ∃ b ∈ S, (a,b) ∈ C then S else insert a S

theorem greedy_scan (C : Finset (G×G)) {xs : List G} (h : xs.Nodup) :
    Endpoints.Scan C xs.toFinset (greedy C xs) := by
  induction xs with
  | nil => exact .start
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    have ne : a ∉ xs.toFinset := by simpa
    rw [List.toFinset_cons,greedy]
    split
    · exact .skip (ih tail) ne (by assumption)
    · rename_i clear
      exact .take (ih tail) ne (fun b hb hit => clear ⟨b,hb,hit⟩)

theorem greedy_grows (C : Finset (G×G)) (xs ys : List G) :
    greedy C ys ⊆ greedy C (xs ++ ys) := by
  induction xs with
  | nil => exact Subset.rfl
  | cons a xs ih =>
    rw [List.cons_append,greedy]
    split
    · exact ih
    · exact ih.trans (subset_insert _ _)

def positions (A : Finset G) := (univ : Finset ↥A).toList

def front (A : Finset G) (z : ℕ) :=
  (((positions A).take z).map Subtype.val).toFinset

theorem front_size {z : ℕ} (size : z ≤ A.card) : front A z ∈ A.powersetCard z := by
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  · intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact a.property
  have nodup : ((positions A).take z).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) (nodup_toList _)
  rw [front,List.toFinset_card_of_nodup (nodup.map Subtype.val_injective),List.length_map,
    List.length_take,positions,length_toList,card_univ,Fintype.card_coe,min_eq_left size]

def sequence (π : Equiv.Perm ↥A) (xs : List ↥A) :=
  (xs.map (fun v => (π v).val)).reverse

omit [DecidableEq G] in
theorem sequence_ok (π : Equiv.Perm ↥A) {xs : List ↥A} (h : xs.Nodup) :
    (sequence π xs).Nodup :=
  List.nodup_reverse.mpr (h.map (Subtype.val_injective.comp π.injective))

theorem sequence_front (π : Equiv.Perm ↥A) (z : ℕ) :
    (sequence π ((positions A).take z)).toFinset = shuffle π (front A z) := by
  ext v
  rw [sequence,List.toFinset_reverse,List.mem_toFinset,List.mem_map,shuffle_mem]
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),e⟩
  rintro ⟨a,ha,e⟩
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have := Subtype.ext eq
  exact ⟨a,this ▸ hb,e⟩

theorem sequence_full (π : Equiv.Perm ↥A) :
    (sequence π (positions A)).toFinset = A := by
  ext v
  rw [sequence,List.toFinset_reverse,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,_,rfl⟩
    exact (π a).property
  intro hv
  exact ⟨π.symm ⟨v,hv⟩,mem_toList.mpr (mem_univ _),by simp⟩

def takeAll (C : Finset (G×G)) (π : Equiv.Perm ↥A) :=
  greedy C (sequence π (positions A))

theorem takeAll_scan (C : Finset (G×G)) (π : Equiv.Perm ↥A) :
    Endpoints.Scan C A (takeAll C π) :=
  by
    have g := greedy_scan C (sequence_ok π (xs:=positions A) (nodup_toList _))
    rw [sequence_full] at g
    exact g

theorem takeAll_prefix (C : Finset (G×G)) (π : Equiv.Perm ↥A) (z : ℕ) :
    After A C (shuffle π (front A z)) (takeAll C π) := by
  refine ⟨takeAll_scan C π,greedy C (sequence π ((positions A).take z)),?_,?_⟩
  · have eq : sequence π (positions A) =
        sequence π ((positions A).drop z) ++ sequence π ((positions A).take z) := by
      simp only [sequence,← List.reverse_append,← List.map_append,List.take_append_drop]
    rw [takeAll,eq]
    exact greedy_grows _ _ _
  rw [← sequence_front]
  exact greedy_scan _ (sequence_ok _ (List.Nodup.sublist (List.take_sublist _ _) (nodup_toList _)))

end ModularGame.Operational
