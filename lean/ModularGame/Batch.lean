import ModularGame.Packing

/-!
# Executing an arbitrary ordering of a disjoint batch

The length charged to each insertion equals the length of its path at
the start of the entire batch. In particular, sequential mutations do
not increase the sum of those lengths.
-/
open Finset
noncomputable section
namespace ModularGame
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {B : Finset (Triple I G)} {C : Finset I} {P : Finset G} {f : Triple I G → Prop}

def indices (B : Finset (Triple I G)) := B.image Prod.fst

def slots (B : Finset (Triple I G)) := B.biUnion fun a => {a.2.1, a.2.2}

omit [DecidableEq G] in
theorem Packed.card_indices (pack : Packed B) : (indices B).card = B.card := by
  apply card_image_iff.mpr
  intro a ha b hb eq
  by_contra ne
  exact (pack ha hb ne).1 eq

omit [DecidableEq I] in
theorem Packed.card_slots (pack : Packed B) (pairs : ∀ a ∈ B, a.2.1 ≠ a.2.2) :
    (slots B).card = 2 * B.card := by
  have hd : (↑B : Set (Triple I G)).PairwiseDisjoint (fun a => ({a.2.1,a.2.2} : Finset G)) := by
    intro a ha b hb ne
    obtain ⟨_, e, f, g, h⟩ := pack ha hb ne
    apply disjoint_left.mpr
    intro s hs ht
    simp only [mem_insert, mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> tauto
  rw [slots, card_biUnion hd, sum_const_nat (fun a ha => card_pair (pairs a ha)), mul_comm]

theorem Scan.indices_subset (scan : Scan f C P B) : indices B ⊆ C := by
  intro i hi
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  exact (scan.members a ha).1

theorem Scan.slots_subset (scan : Scan f C P B) : slots B ⊆ P := by
  intro u hu
  obtain ⟨a, ha, h⟩ := mem_biUnion.mp hu
  obtain ⟨_, hs, ht, _⟩ := scan.members a ha
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl <;> assumption

theorem Scan.sizes (scan : Scan f C P B) :
    (C \ indices B).card + B.card = C.card ∧
    (P \ slots B).card + 2 * B.card = P.card := by
  have hi := card_sdiff_add_card_eq_card scan.indices_subset
  have hp := card_sdiff_add_card_eq_card scan.slots_subset
  rw [scan.packed.card_indices] at hi
  rw [scan.packed.card_slots (fun a ha => (scan.members a ha).2.2.2.1)] at hp
  exact ⟨hi, hp⟩

namespace Matching
variable [AddCommGroup G]
variable {M : Matching I G} {x : I → G} {h : G}

def Ready (M : Matching I G) (x : I → G) (h : G) (a : Triple I G) :=
  a.1 ∉ M.used ∧ M.Free a.2.1 ∧ M.Free a.2.2 ∧ a.2.1 ≠ a.2.2 ∧ h = x a.1 + a.2.1 + a.2.2

def runBatch (x : I → G) (h : G) (M : Matching I G) : List (Triple I G) → Matching I G
  | [] => M
  | a :: L => runBatch x h (M.extend x h a.2.1 a.2.2 a.1) L

def batchWork (M : Matching I G) (x : I → G) (h : G) (B : Finset (Triple I G)) :=
  ∑ a ∈ B, (M.path x h a.2.1).card

omit [DecidableEq I] [DecidableEq G] in
theorem batchWork_le (ok : M.Valid x) (pack : Packed B)
    (ready : ∀ a ∈ B, M.Ready x h a) : M.batchWork x h B ≤ M.used.card := by
  refine sum_path_le ok h B (fun a => a.2.1) (fun a ha => (ready a ha).2.1) ?_
  intro a ha b hb eq
  by_contra ne
  exact (pack ha hb ne).2.1 eq

variable [Fintype G]

/-- Every ordering of the selected triples works with the same path count. -/
theorem batch_exec (ok : M.Valid x) (L : List (Triple I G)) (nodup : L.Nodup)
    (pack : Packed L.toFinset) (ready : ∀ a ∈ L.toFinset, M.Ready x h a) :
    Exec x M (runBatch x h M L) (M.batchWork x h L.toFinset) ∧
    (runBatch x h M L).used = M.used ∪ indices L.toFinset ∧
    ∀ u, M.Free u → u ∉ slots L.toFinset → (runBatch x h M L).Free u := by
  induction L generalizing M with
  | nil =>
    simp [runBatch, batchWork, indices, slots]
    exact .nil M
  | cons a L ih =>
    rw [List.nodup_cons] at nodup
    have na : a ∉ L.toFinset := by simpa using nodup.1
    rw [List.toFinset_cons, Packed, coe_insert, Set.pairwise_insert] at pack
    rw [List.toFinset_cons] at ready
    obtain ⟨hi, hs, ht, hst, hh⟩ := ready a (mem_insert_self _ _)
    have sep : ∀ b ∈ L.toFinset, Apart b a :=
      fun b hb => (pack.2 b hb (fun e => na (e ▸ hb))).2
    have first := Exec.one ok hs ht hst hi hh
    let N := M.extend x h a.2.1 a.2.2 a.1
    have next : ∀ b ∈ L.toFinset, N.Ready x h b := by
      intro b hb
      obtain ⟨hj, hu, hv, huv, same⟩ := ready b (mem_insert_of_mem hb)
      obtain ⟨ne, us, ut, vs, vt⟩ := sep b hb
      exact ⟨by simp [N, ne, hj], extend_free ok hs hu us ut,
        extend_free ok hs hv vs vt, huv, same⟩
    obtain ⟨rest, used, free⟩ := ih (first.valid ok) nodup.2 pack.1 next
    have work : N.batchWork x h L.toFinset = M.batchWork x h L.toFinset := by
      apply sum_congr rfl
      intro b hb
      have hu := (ready b (mem_insert_of_mem hb)).2.1
      rw [show N.path x h b.2.1 = M.path x h b.2.1 from
        path_extend_eq ok hs hu (sep b hb).2.1 (sep b hb).2.2.1 ht hi hh]
    rw [runBatch, List.toFinset_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [batchWork, sum_insert na, ← show N.batchWork x h L.toFinset =
        ∑ b ∈ L.toFinset, (M.path x h b.2.1).card from work]
      exact first.trans rest
    · rw [used, extend_used, indices, indices, image_insert, insert_union, union_insert]
    · intro u hu residual
      simp only [slots, biUnion_insert, mem_union, mem_insert, mem_singleton,
        not_or] at residual
      exact free u (extend_free ok hs hu residual.1.1 residual.1.2) residual.2

end Matching

variable [AddCommGroup G] [Fintype I] [Fintype G]
variable {M : Matching I G} {x : I → G} {h : G}

theorem Scan.pending_after
    (scan : Scan f C P B) (ok : M.Valid x) (shared : Common x h f)
    (hy : C ⊆ M.pending) (ha : P ⊆ M.holes) :
    (Matching.runBatch x h M B.toList).pending = M.pending \ indices B := by
  have ready : ∀ a ∈ B, M.Ready x h a := by
    intro a ha'
    obtain ⟨hi, hs, ht, hst, yes⟩ := scan.members a ha'
    exact ⟨Matching.mem_pending.mp (hy hi), Matching.mem_holes.mp (ha hs),
      Matching.mem_holes.mp (ha ht), hst, (shared _ yes).symm⟩
  have r := Matching.batch_exec ok B.toList B.nodup_toList
    (by simpa using scan.packed) (by simpa using ready)
  rw [toList_toFinset] at r
  ext i
  simp [Matching.mem_pending, r.2.1]

/-- A batch removes one candidate index and two candidate holes per
insertion. The returned holes can wait for the next block. -/
theorem Scan.execute (scan : Scan f C P B) (ok : M.Valid x)
    (same : Common x h f) (hc : C ⊆ M.pending) (hp : P ⊆ M.holes) :
    let N := Matching.runBatch x h M B.toList
    let c := M.batchWork x h B
    Matching.Exec x M N c ∧ c ≤ M.used.card ∧
      N.pending.card + B.card = M.pending.card ∧
      C \ indices B ⊆ N.pending ∧ P \ slots B ⊆ N.holes := by
  have ready : ∀ a ∈ B, M.Ready x h a := by
    intro a ha
    obtain ⟨hi, hs, ht, hst, yes⟩ := scan.members a ha
    exact ⟨Matching.mem_pending.mp (hc hi), Matching.mem_holes.mp (hp hs),
      Matching.mem_holes.mp (hp ht), hst, (same _ yes).symm⟩
  have r := Matching.batch_exec ok B.toList B.nodup_toList
    (by simpa using scan.packed) (by simpa using ready)
  rw [toList_toFinset] at r
  obtain ⟨exe, used, free⟩ := r
  have left : (Matching.runBatch x h M B.toList).pending = M.pending \ indices B := by
    ext i
    simp [Matching.mem_pending, used]
  refine ⟨exe, Matching.batchWork_le ok scan.packed ready, ?_, ?_, ?_⟩
  · rw [left, ← scan.packed.card_indices]
    exact card_sdiff_add_card_eq_card (scan.indices_subset.trans hc)
  · rw [left]
    exact sdiff_subset_sdiff hc Subset.rfl
  · intro u hu
    obtain ⟨hu', hno⟩ := mem_sdiff.mp hu
    exact Matching.mem_holes.mpr (free u (Matching.mem_holes.mp (hp hu')) hno)

end ModularGame
