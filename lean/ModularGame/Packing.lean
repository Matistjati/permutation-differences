import ModularGame.Execution

/-!
# Greedy disjoint triples

A scan considers each candidate index once, in any order. When there is an
eligible pair of remaining holes it selects a pair and removes both holes.
Counting ordered pairs doubles the number of triples but leaves the algorithm
unchanged for symmetric eligibility.
-/

open Finset
noncomputable section
namespace ModularGame

abbrev Triple (I G : Type*) := I × G × G

variable {I G : Type*}

def Apart (a b : Triple I G) : Prop :=
  a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.1 ≠ b.2.2 ∧ a.2.2 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2

theorem Apart.symm {a b : Triple I G} (h : Apart a b) : Apart b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.2.2.2.symm⟩

def Packed (B : Finset (Triple I G)) := (↑B : Set (Triple I G)).Pairwise Apart

def Eligible (f : Triple I G → Prop) (C : Finset I) (P : Finset G) (a : Triple I G) :=
  a.1 ∈ C ∧ a.2.1 ∈ P ∧ a.2.2 ∈ P ∧ a.2.1 ≠ a.2.2 ∧ f a

def hits (f : Triple I G → Prop) (C : Finset I) (P : Finset G) : Finset (Triple I G) := by
  classical
  exact (C ×ˢ P.offDiag).filter f

variable {f : Triple I G → Prop} {C : Finset I} {P : Finset G} {B : Finset (Triple I G)}
  {a : Triple I G}

theorem mem_hits : a ∈ hits f C P ↔ Eligible f C P a := by
  simp only [hits, mem_filter, mem_product, mem_offDiag, Eligible, and_assoc]

variable [DecidableEq I] [DecidableEq G]

/-- Every skipped index lacks an eligible pair at the time of its scan. -/
inductive Scan (f : Triple I G → Prop) :
    Finset I → Finset G → Finset (Triple I G) → Prop
  | nil (P : Finset G) : Scan f ∅ P ∅
  | skip {C : Finset I} {P : Finset G} {B : Finset (Triple I G)} {i : I}
      (hi : i ∉ C)
      (no : ¬∃ s ∈ P, ∃ t ∈ P, s ≠ t ∧ f (i,s,t))
      (next : Scan f C P B) : Scan f (insert i C) P B
  | take {C : Finset I} {P : Finset G} {B : Finset (Triple I G)} {i : I} {s t : G}
      (hi : i ∉ C) (hs : s ∈ P) (ht : t ∈ P) (hst : s ≠ t) (yes : f (i,s,t))
      (next : Scan f C ((P.erase s).erase t) B) :
      Scan f (insert i C) P (insert (i,s,t) B)

theorem scan_exists (f : Triple I G → Prop) (C : Finset I) (P : Finset G) :
    ∃ B, Scan f C P B := by
  induction C using Finset.induction_on generalizing P with
  | empty => exact ⟨∅, .nil P⟩
  | @insert i C hi ih =>
    by_cases h : ∃ s ∈ P, ∃ t ∈ P, s ≠ t ∧ f (i,s,t)
    · obtain ⟨s, hs, t, ht, hst, yes⟩ := h
      obtain ⟨B, next⟩ := ih ((P.erase s).erase t)
      exact ⟨_, .take hi hs ht hst yes next⟩
    · obtain ⟨B, next⟩ := ih P
      exact ⟨B, .skip hi h next⟩

theorem Scan.members (scan : Scan f C P B) : ∀ a ∈ B, Eligible f C P a := by
  induction scan with
  | nil => simp
  | @skip C P B i _ _ _ ih =>
    intro a ha
    obtain ⟨hc, h⟩ := ih a ha
    exact ⟨mem_insert_of_mem hc, h⟩
  | @take C P B i s t _ hs ht hst yes _ ih =>
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨mem_insert_self _ _, hs, ht, hst, yes⟩
    · obtain ⟨hc, h1, h2, h⟩ := ih a ha
      exact ⟨mem_insert_of_mem hc, mem_of_mem_erase (mem_of_mem_erase h1),
        mem_of_mem_erase (mem_of_mem_erase h2), h⟩

theorem Scan.packed (scan : Scan f C P B) : Packed B := by
  induction scan with
  | nil => simp [Packed]
  | skip _ _ _ ih => exact ih
  | @take C P B i s t hi _ _ _ _ next ih =>
    rw [Packed, coe_insert, Set.pairwise_insert]
    refine ⟨ih, ?_⟩
    intro b hb _
    obtain ⟨hc, h1, h2, _⟩ := next.members b hb
    obtain ⟨h1t, h1'⟩ := mem_erase.mp h1
    obtain ⟨h2t, h2'⟩ := mem_erase.mp h2
    have sep : Apart b (i,s,t) :=
      ⟨fun e => hi ((show b.1 = i from e) ▸ hc), (mem_erase.mp h1').1, h1t, (mem_erase.mp h2').1, h2t⟩
    exact ⟨sep.symm, sep⟩

/-- Deleting holes cannot create a pair for an index skipped earlier. -/
theorem Scan.covers (scan : Scan f C P B) :
    ∀ a, Eligible f C P a → ∃ b ∈ B, ¬Apart a b := by
  induction scan with
  | nil => simp [Eligible]
  | @skip C P B i _ no _ ih =>
    rintro ⟨j,s,t⟩ ⟨hj, hs, ht, hst, ha⟩
    change j ∈ insert i C at hj
    rcases mem_insert.mp hj with rfl | hj
    · exact (no ⟨s, hs, t, ht, hst, ha⟩).elim
    · exact ih _ ⟨hj, hs, ht, hst, ha⟩
  | @take C P B i s t _ _ _ _ _ _ ih =>
    intro a ha
    by_cases ap : Apart a (i,s,t)
    · obtain ⟨hj, hu, hv, h⟩ := ha
      obtain ⟨aj, aus, aut, avs, avt⟩ := ap
      obtain ⟨b, hb, e⟩ := ih a ⟨(mem_insert.mp hj).resolve_left aj,
        mem_erase.mpr ⟨aut, mem_erase.mpr ⟨aus, hu⟩⟩,
        mem_erase.mpr ⟨avt, mem_erase.mpr ⟨avs, hv⟩⟩, h⟩
      exact ⟨b, mem_insert_of_mem hb, e⟩
    · exact ⟨_, mem_insert_self _ _, ap⟩

variable [AddCommGroup G] {x : I → G} {h : G}

def Common (x : I → G) (h : G) (f : Triple I G → Prop) :=
  ∀ a, f a → x a.1 + a.2.1 + a.2.2 = h

omit [DecidableEq G] in
theorem Common.index_degree (same : Common x h f) (C : Finset I) (P : Finset G) (i : I) :
    ((hits f C P).filter (fun a => a.1 = i)).card ≤ P.card := by
  apply card_le_card_of_injOn (fun a => a.2.1)
  · intro a ha
    exact (mem_hits.mp (mem_filter.mp ha).1).2.1
  · intro a ha b hb eq
    obtain ⟨ha', ai⟩ := mem_filter.mp ha
    obtain ⟨hb', bi⟩ := mem_filter.mp hb
    have e := (same a (mem_hits.mp ha').2.2.2.2).trans (same b (mem_hits.mp hb').2.2.2.2).symm
    have eq1 := ai.trans bi.symm
    change a.2.1 = b.2.1 at eq
    rw [eq1, eq] at e
    exact Prod.ext eq1 (Prod.ext eq (add_left_cancel e))

omit [DecidableEq I] in
theorem Common.first_degree (same : Common x h f) (C : Finset I) (P : Finset G) (s : G) :
    ((hits f C P).filter (fun a => a.2.1 = s)).card ≤ C.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    exact (mem_hits.mp (mem_filter.mp ha).1).1
  · intro a ha b hb eq
    obtain ⟨ha', ai⟩ := mem_filter.mp ha
    obtain ⟨hb', bi⟩ := mem_filter.mp hb
    have e := (same a (mem_hits.mp ha').2.2.2.2).trans (same b (mem_hits.mp hb').2.2.2.2).symm
    have eq1 := ai.trans bi.symm
    rw [eq1, eq] at e
    exact Prod.ext eq (Prod.ext eq1 (add_left_cancel e))

omit [DecidableEq I] in
theorem Common.second_degree (same : Common x h f) (C : Finset I) (P : Finset G) (s : G) :
    ((hits f C P).filter (fun a => a.2.2 = s)).card ≤ C.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    exact (mem_hits.mp (mem_filter.mp ha).1).1
  · intro a ha b hb eq
    obtain ⟨ha', ai⟩ := mem_filter.mp ha
    obtain ⟨hb', bi⟩ := mem_filter.mp hb
    have e := (same a (mem_hits.mp ha').2.2.2.2).trans (same b (mem_hits.mp hb').2.2.2.2).symm
    have eq1 := ai.trans bi.symm
    rw [eq1, eq] at e
    exact Prod.ext eq (Prod.ext (add_left_cancel (add_right_cancel e)) eq1)

def neighbors (f : Triple I G → Prop) (C : Finset I) (P : Finset G) (b : Triple I G) :=
  (hits f C P).filter (fun a => a.1 = b.1 ∨ a.2.1 = b.2.1 ∨ a.2.1 = b.2.2 ∨
    a.2.2 = b.2.1 ∨ a.2.2 = b.2.2)

private theorem filter_or_le {T : Type*} [DecidableEq T] (A : Finset T)
    (p q : T → Prop) [DecidablePred p] [DecidablePred q] {u v : ℕ}
    (hp : (A.filter p).card ≤ u) (hq : (A.filter q).card ≤ v) :
    (A.filter (fun a => p a ∨ q a)).card ≤ u+v := by
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add hp hq)

omit [AddCommGroup G] in
theorem Scan.count_by_degree (scan : Scan f C P B) {k : ℕ}
    (di : ∀ i, ((hits f C P).filter (fun a => a.1 = i)).card ≤ k)
    (ds : ∀ s, ((hits f C P).filter (fun a => a.2.1 = s)).card ≤ k)
    (dt : ∀ t, ((hits f C P).filter (fun a => a.2.2 = t)).card ≤ k) :
    (hits f C P).card ≤ 5 * k * B.card := by
  have bound (b : Triple I G) : (neighbors f C P b).card ≤ 5 * k := by
    have h1 := di b.1
    have h2 := ds b.2.1
    have h3 := ds b.2.2
    have h4 := dt b.2.1
    have h5 := dt b.2.2
    have h45 := filter_or_le _ _ _ h4 h5
    have h345 := filter_or_le _ _ _ h3 h45
    have h2345 := filter_or_le _ _ _ h2 h345
    exact (filter_or_le _ _ _ h1 h2345).trans (by omega)
  have sub : hits f C P ⊆ B.biUnion (neighbors f C P) := by
    intro a ha
    obtain ⟨b, hb, h⟩ := scan.covers a (mem_hits.mp ha)
    refine mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨ha, ?_⟩⟩
    unfold Apart at h
    tauto
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ b ∈ B, (neighbors f C P b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ B, 5 * k :=
      sum_le_sum fun b _ => bound b
    _ = _ := by simp [Nat.mul_comm]

/-- A scan accepts at least (number of eligible ordered triples)/(5k). -/
theorem Scan.count (scan : Scan f C P B) (same : Common x h f) {k : ℕ}
    (hc : C.card ≤ k) (hp : P.card ≤ k) :
    (hits f C P).card ≤ 5 * k * B.card := by
  exact scan.count_by_degree (fun i => (same.index_degree C P i).trans hp)
    (fun s => (same.first_degree C P s).trans hc)
    (fun t => (same.second_degree C P t).trans hc)

end ModularGame
