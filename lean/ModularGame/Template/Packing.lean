import ModularGame.Appending

/-!
# Shift sampling and deterministic packing for the correction step

This variant inspects all template and first-label pairs at a sampled
shift. Removing high-degree records before a maximal scan avoids
introducing any extra random variables for the packing.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template

variable {J G : Type*}

def adjacent (C : J → J → Prop) (E : Finset J) (a : J) := E.filter (C a)

theorem mem_adjacent {C : J → J → Prop} {E : Finset J} {a b : J} :
    b ∈ adjacent C E a ↔ b ∈ E ∧ C a b := mem_filter

def bill (C : J → J → Prop) (E : Finset J) := ∑ a ∈ E, (adjacent C E a).card

theorem bill_ite (C : J → J → Prop) (E : Finset J) :
    bill C E = ∑ a ∈ E, ∑ b ∈ E, if C a b then 1 else 0 := by
  simp only [bill,adjacent,card_filter]

theorem bill_flip (C : J → J → Prop) (E : Finset J) :
    bill (fun a b => C b a) E = bill C E := by
  rw [bill_ite,bill_ite,sum_comm]

theorem bill_or (C D : J → J → Prop) (E : Finset J) :
    bill (fun a b => C a b ∨ D a b) E ≤ bill C E + bill D E := by
  unfold bill
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro b hb
  obtain ⟨mem,h | h⟩ := mem_adjacent.mp hb
  · exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem,h⟩)

def tally (p : Finset J → J → ℕ) (E : Finset J) := ∑ a ∈ E, p E a

def light (p : Finset J → J → ℕ) (E : Finset J) (r : ℕ) :=
  E.filter fun a => p E a ≤ 8*r

structure Scan (C : J → J → Prop) (p : Finset J → J → ℕ)
    (E : Finset J) (r : ℕ) (S : Finset J) : Prop where
  inside : S ⊆ light p E r
  clean : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ C a b
  covers : ∀ b ∈ light p E r, ∃ a ∈ S, C a b

variable {C : J → J → Prop} {p : Finset J → J → ℕ} {E S : Finset J} {r : ℕ}

theorem greedy (sym : ∀ a b, C a b → C b a) (refl : ∀ a, C a a)
    (V : Finset J) :
    ∃ S ⊆ V, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ C a b) ∧ (∀ b ∈ V, ∃ a ∈ S, C a b) := by
  induction V using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert b V out ih =>
    obtain ⟨S,sub,clean,cover⟩ := ih
    by_cases h : ∃ a ∈ S, C a b
    · refine ⟨S,sub.trans (subset_insert _ _),clean,?_⟩
      intro c hc
      rcases mem_insert.mp hc with rfl|old
      · exact h
      exact cover _ old
    refine ⟨insert b S,insert_subset_insert b sub,?_,?_⟩
    · intro a ha d hd ne
      rcases mem_insert.mp ha with aa | aa <;> rcases mem_insert.mp hd with dd | dd
      · exact (ne (aa.trans dd.symm)).elim
      · rw [aa]; exact fun hit => h ⟨_,dd,sym _ _ hit⟩
      · rw [dd]; exact fun hit => h ⟨_,aa,hit⟩
      · exact clean _ aa _ dd ne
    intro c hc
    rcases mem_insert.mp hc with rfl|old
    · exact ⟨_,mem_insert_self _ _,refl _⟩
    obtain ⟨a,ha,conf⟩ := cover c old
    exact ⟨a,mem_insert_of_mem ha,conf⟩

theorem scan_exists (sym : ∀ a b, C a b → C b a) (refl : ∀ a, C a a)
    (p : Finset J → J → ℕ) (E : Finset J) (r : ℕ) : ∃ S, Scan C p E r S := by
  obtain ⟨S,sub,clean,cover⟩ := greedy sym refl (light p E r)
  exact ⟨S,sub,clean,cover⟩

theorem Scan.sub (s : Scan C p E r S) : S ⊆ E := s.inside.trans (filter_subset _ _)

theorem Scan.size (s : Scan C p E r S) (dom : ∀ a, (adjacent C E a).card ≤ p E a) (rp : 0 < r) (cost : tally p E ≤ 4*r*E.card) :
    E.card ≤ 16*r*S.card := by
  let V := light p E r
  have high : (E \ V).card * (8*r) ≤ tally p E := by
    rw [← smul_eq_mul,← sum_const]
    apply le_trans (b:=∑ a ∈ E \ V, p E a) _ (sum_le_sum_of_subset sdiff_subset)
    exact sum_le_sum fun a ha => (le_of_not_ge fun h =>
      (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩))
  have card : (E \ V).card + V.card = E.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have cover : V ⊆ S.biUnion (adjacent C E) := by
    intro b hb
    obtain ⟨a,ha,hit⟩ := s.covers b hb
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨(mem_filter.mp hb).1,hit⟩⟩
  have low : V.card ≤ S.card*(8*r) := by
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    exact sum_le_card_nsmul _ _ _ (fun a ha => (dom a).trans (mem_filter.mp (s.inside ha)).2)
  have half : E.card ≤ 2*V.card := by
    apply Nat.le_of_mul_le_mul_left _ rp
    linarith only [high.trans cost,congrArg (fun t => r*t) card]
  linarith

variable [Fintype G] [AddCommGroup G] [DecidableEq G] {R : Finset G} {w : J → G}

def onAxis (E : Finset J) (w : J → G) (R : Finset G) (h : G) :=
  E.filter (fun a => h-w a ∈ R)

theorem onAxis_mass (E : Finset J) (w : J → G) (R : Finset G) :
    ∑ h, (onAxis E w R h).card = E.card * R.card := by
  unfold onAxis
  simp only [card_filter]
  rw [sum_comm]
  have line (a : J) (_ : a ∈ E) : (∑ h, if h-w a ∈ R then 1 else 0) = R.card := by
    rw [show (∑ h, if h-w a ∈ R then 1 else 0) =
      ∑ h, if h ∈ R then 1 else 0 from (Equiv.subRight (w a)).sum_comp
        (fun h => if h ∈ R then (1:ℕ) else 0)]
    simp
  rw [sum_congr rfl line,sum_const,smul_eq_mul]

def axes (p : Finset J → J → ℕ) (E : Finset J) (w : J → G) (R : Finset G) (r : ℕ) :=
  univ.filter (fun h =>
    E.card*R.card ≤ 4*Fintype.card G*(onAxis E w R h).card ∧
    tally p (onAxis E w R h) ≤ 4*r*(onAxis E w R h).card)

theorem axis_weight (rp : 0 < r)
    (cost : ∑ h, tally p (onAxis E w R h) ≤ r*(E.card*R.card)) :
    E.card*R.card ≤ 2*∑ h ∈ axes p E w R r, (onAxis E w R h).card := by
  let mass := E.card*R.card
  let n := Fintype.card G
  let F := axes p E w R r
  let N (h : G) := (onAxis E w R h).card
  have point (h : G) (_ : h ∈ univ) :
      4*n*r*N h ≤ (if h ∈ F then 4*n*r*N h else 0) + r*mass +
        n*tally p (onAxis E w R h) := by
    split
    · omega
    next bad =>
      by_cases low : mass ≤ 4*n*N h
      · have large : 4*r*N h ≤ tally p (onAxis E w R h) := by
          exact le_of_not_ge (fun cheap => bad (mem_filter.mpr ⟨mem_univ _,low,cheap⟩))
        linarith only [Nat.mul_le_mul_left n large,Nat.zero_le (r*mass)]
      linarith only [Nat.mul_le_mul_left r (le_of_not_ge low),
        Nat.zero_le (n*tally p (onAxis E w R h))]
  have tot := sum_le_sum point
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_filter,
    sum_const,card_univ,smul_eq_mul,← mul_sum] at tot
  have eq : univ.filter (fun h => h ∈ F) = F := by ext; simp
  rw [eq,← mul_sum,show (∑ h, N h) = mass from onAxis_mass _ _ _] at tot
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Fintype.card_pos (α:=G)) rp)
  change n*r*mass ≤ n*r*(2*∑ h ∈ F, N h)
  change _ ≤ _ + n*(r*mass) + _ at tot
  change _ ≤ r*mass at cost
  linarith only [tot,Nat.mul_le_mul_left n cost]

end ModularGame.Template
