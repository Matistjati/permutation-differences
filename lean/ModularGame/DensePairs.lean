import ModularGame.DenseSums

/-!
# Realizing all indices selected by the heavy-sum rule
-/
open Finset
noncomputable section
namespace ModularGame.Dense
variable {I G : Type*} [DecidableEq G] [AddCommGroup G]
  {S T : Finset G} {C D : Finset I} {x : I → G} {w h : G}

def available (S : Finset G) (w : G) := S.offDiag.filter (fun a => key id id a = w)

theorem mem_available {p : G × G} :
    p ∈ available S w ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ p.1+p.2 = w := by
  rw [available, mem_filter, mem_offDiag]
  simp [key, and_assoc]

theorem avoid_bound {A : Finset (G × G)} {R U : Finset G}
    (sum : ∀ a ∈ A, a.1+a.2 = w) (block : ∀ a ∈ A, a.1 ∈ R ∨ a.2 ∈ U) :
    A.card ≤ R.card + U.card := by
  have h₁ : (A.filter (fun a => a.1 ∈ R)).card ≤ R.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ ha => (mem_filter.mp ha).2
    · intro a ha b hb eq
      have e := (sum a (mem_filter.mp ha).1).trans (sum b (mem_filter.mp hb).1).symm
      rw [eq] at e
      exact Prod.ext eq (add_left_cancel e)
  have h₂ : (A.filter (fun a => a.2 ∈ U)).card ≤ U.card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ ha => (mem_filter.mp ha).2
    · intro a ha b hb eq
      have e := (sum a (mem_filter.mp ha).1).trans (sum b (mem_filter.mp hb).1).symm
      rw [eq] at e
      exact Prod.ext (add_right_cancel e) eq
  have eq := filter_eq_self.mpr block
  rw [filter_or] at eq
  exact (congrArg Finset.card eq.symm).le.trans ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))

theorem pair_survives (enough : 2*T.card < multiplicity S w) :
    ∃ p ∈ available S w, p.1 ∉ T ∧ p.2 ∉ T := by
  by_contra! h
  have block : ∀ p ∈ available S w, p.1 ∈ T ∨ p.2 ∈ T := by
    intro p hp
    exact or_iff_not_imp_left.mpr (h p hp)
  have bound := avoid_bound (fun _ hp => (mem_available.mp hp).2.2.2) block
  rw [← two_mul] at bound
  exact (not_le_of_gt enough) bound

def accept (x : I → G) (h : G) (a : Triple I G) := x a.1 + a.2.1 + a.2.2 = h

omit [DecidableEq G] in
theorem same (x : I → G) (h : G) : Common x h (accept x h) := fun _ ha => ha

def limit (S : Finset G) := quota S.offDiag.card (8*(sums S).card)

theorem enough (two : 2 ≤ S.card) {j : ℕ} (hj : j < limit S) (hw : w ∈ heavy S) :
    4*j < multiplicity S w := by
  have hk := sums_pos two
  have pp : 0 < S.offDiag.card := by
    rw [pair_count]
    exact Nat.mul_pos (by omega) (by omega)
  have low := (mem_filter.mp hw).2
  have bound : j * (8*(sums S).card) ≤ S.offDiag.card - 1 :=
    Nat.mul_le_of_le_div _ _ _ (by unfold limit quota at hj; omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 2*(sums S).card)
  calc
    _ = j * (8*(sums S).card) := by ring
    _ < S.offDiag.card := by omega
    _ ≤ _ := low

variable [DecidableEq I]

theorem realize_all {B : Finset (Triple I G)}
    (two : 2 ≤ S.card) (selected : D ⊆ qualified S C x h)
    (cnt : D.card ≤ limit S) (scan : Scan (accept x h) D S B) :
    indices B = D := by
  apply Subset.antisymm scan.indices_subset
  intro i hi
  by_contra hn
  have size : B.card < D.card := by
    rw [← scan.packed.card_indices]
    exact card_lt_card ⟨scan.indices_subset, fun e => hn (e hi)⟩
  have ht := (mem_filter.mp (selected hi)).2
  have low := enough two (size.trans_le cnt) ht
  have many : 2*(slots B).card < multiplicity S (h-x i) := by
    rw [scan.packed.card_slots (fun a ha => (scan.members a ha).2.2.2.1)]
    omega
  obtain ⟨⟨s,t⟩, hp, hs, ht'⟩ := pair_survives many
  obtain ⟨ps, pt, ne, e⟩ := mem_available.mp hp
  have ok : accept x h (i,s,t) := by
    change x i + s + t = h
    change s + t = h - x i at e
    rw [add_assoc, e]
    abel
  obtain ⟨a, ha, conflict⟩ := scan.covers (i,s,t) ⟨hi, ps, pt, ne, ok⟩
  have si : i ≠ a.1 := fun e => hn (mem_image.mpr ⟨a, ha, e.symm⟩)
  have sa : a.2.1 ∈ slots B := mem_biUnion.mpr ⟨a, ha, mem_insert_self _ _⟩
  have ta : a.2.2 ∈ slots B := mem_biUnion.mpr ⟨a, ha, by simp⟩
  exact conflict ⟨si, fun e => hs (e.symm ▸ sa), fun e => hs (e.symm ▸ ta),
    fun e => ht' (e.symm ▸ sa), fun e => ht' (e.symm ▸ ta)⟩

end ModularGame.Dense
