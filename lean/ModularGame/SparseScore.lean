import ModularGame.Frequency
import ModularGame.Packing

/-!
# Scoring a sparse batch

The integer convolution score is clipped at zero. Since its maximum is
strictly positive for an active batch, clipping preserves the maximizers.
-/
open Finset
noncomputable section
namespace ModularGame.Sparse
open Energy
variable {I G : Type*} [DecidableEq G] [AddCommGroup G]
  (P A : Finset G) (X Y : Finset I) (x : I → G) (τ : ℕ)

def pairs := A.offDiag.filter (fun p => Q P (key id id p) ≤ τ)

def bad := (A ×ˢ Y).filter (fun a => τ < D P X x (key id x a))

def credit (h : G) := freq (Y ×ˢ pairs P A τ) (key x (key id id)) h

def penalty (h : G) := freq (bad P A X Y x τ ×ˢ A) (key (key id x) id) h

def score (h : G) := credit P A Y x τ h - 2 * penalty P A X Y x τ h

def good (h : G) (a : Triple I G) :=
  x a.1 + a.2.1 + a.2.2 = h ∧ Q P (a.2.1 + a.2.2) ≤ τ ∧
  D P X x (x a.1 + a.2.1) ≤ τ ∧ D P X x (x a.1 + a.2.2) ≤ τ


theorem same (h : G) : Common x h (good P X x τ h) := fun _ ha => ha.1

theorem score_formula [Fintype G] (h : G) :
    score P A X Y x τ h =
      conv (fun z => if Q P z ≤ τ then freq A.offDiag (key id id) z else 0)
        (freq Y x) h -
      2 * conv (fun z => if τ < D P X x z then D A Y x z else 0) (mark A) h := by
  have a : freq (pairs P A τ) (key id id) =
      fun z => if Q P z ≤ τ then freq A.offDiag (key id id) z else 0 :=
    funext fun z => freq_filtered A.offDiag (key id id) (fun u => Q P u ≤ τ) z
  have b : freq (bad P A X Y x τ) (key id x) =
      fun z => if τ < D P X x z then D A Y x z else 0 := by
    funext z
    rw [D_eq A Y x z]
    exact freq_filtered (A ×ˢ Y) (key id x) (fun u => τ < D P X x u) z
  have c : freq A id = mark A := by
    funext z
    rw [freq, card_filter]
    simp [mark]
  rw [score, credit, penalty, freq_swap, freq_product, freq_product, a, b, c]

variable {P A X Y x τ}
variable [Fintype G]

theorem pair_losses (ap : A ⊆ P) (pos : 0 < τ)
    (bound : 4 * pureEnergy P ≤ τ * (A.card * (A.card-1))) :
    3 * (A.card * (A.card-1)) ≤ 4 * (pairs P A τ).card := by
  have sub : A.offDiag ⊆ P ×ˢ P := by
    intro a ha
    exact mem_product.mpr ⟨ap (mem_offDiag.mp ha).1, ap (mem_offDiag.mp ha).2.1⟩
  let B := A.offDiag.filter (fun a => τ < Q P (key id id a))
  have rare : τ * B.card ≤ pureEnergy P :=
    rare_count (f := key id id) sub (Q_eq P) τ
  have count : (pairs P A τ).card + B.card = A.card * (A.card-1) := by
    have e := card_filter_add_card_filter_not (s := A.offDiag)
      (fun a => Q P (key id id a) ≤ τ)
    have he : A.offDiag.filter (fun a => ¬Q P (key id id a) ≤ τ) = B := by
      ext a
      unfold B
      rw [mem_filter, mem_filter]
      simp only [not_le]
    rw [he, offDiag_card] at e
    rw [Nat.mul_sub, mul_one]
    exact e
  have loss : 4 * B.card ≤ A.card * (A.card-1) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← mul_assoc, mul_comm τ 4, mul_assoc]
    exact (Nat.mul_le_mul_left _ rare).trans bound
  omega

theorem mixed_losses (ap : A ⊆ P) (yx : Y ⊆ X) (pos : 0 < τ)
    (bound : 8 * mixedEnergy P X x ≤ τ * (Y.card * (A.card-1))) :
    8 * (bad P A X Y x τ).card ≤ Y.card * (A.card-1) := by
  have sub : A ×ˢ Y ⊆ P ×ˢ X := by
    intro a ha
    exact mem_product.mpr ⟨ap (mem_product.mp ha).1, yx (mem_product.mp ha).2⟩
  have rare : τ * (bad P A X Y x τ).card ≤ mixedEnergy P X x :=
    rare_count (f := key id x) sub (D_eq P X x) τ
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← mul_assoc, mul_comm τ 8, mul_assoc]
  exact (Nat.mul_le_mul_left _ rare).trans bound

/-- At least half the total triple mass survives the subtraction of the
two types of bad incidence, with overlaps allowed. -/
theorem sum_score (ap : A ⊆ P) (yx : Y ⊆ X) (pos : 0 < τ)
    (pure : 4 * pureEnergy P ≤ τ * (A.card * (A.card-1)))
    (mixed : 8 * mixedEnergy P X x ≤ τ * (Y.card * (A.card-1))) :
    Y.card * (A.card * (A.card-1)) ≤ 2 * ∑ h, score P A X Y x τ h := by
  have credits : ∑ h, credit P A Y x τ h = Y.card * (pairs P A τ).card := by
    unfold credit
    rw [freq_sum, card_product]
  have penalties : ∑ h, penalty P A X Y x τ h = (bad P A X Y x τ).card * A.card := by
    unfold penalty
    rw [freq_sum, card_product]
  have over : ∑ h, credit P A Y x τ h ≤
      ∑ h, (score P A X Y x τ h + 2 * penalty P A X Y x τ h) := by
    apply sum_le_sum
    intro h _
    unfold score
    omega
  rw [credits, sum_add_distrib, ← mul_sum, penalties] at over
  have enough := Nat.mul_le_mul_left Y.card (pair_losses ap pos pure)
  have few := Nat.mul_le_mul_right A.card (mixed_losses ap yx pos mixed)
  generalize A.card - 1 = a at enough few ⊢
  nlinarith only [enough, few, over]

omit [Fintype G] in
theorem score_le_hits (P A : Finset G) (X Y : Finset I) (x : I → G) (τ : ℕ) (h : G) :
    score P A X Y x τ h ≤ (hits (good P X x τ h) Y A).card := by
  classical
  let R := (Y ×ˢ pairs P A τ).filter (fun a => key x (key id id) a = h)
  let F := (bad P A X Y x τ ×ˢ A).filter (fun a => key (key id x) id a = h)
  let H := hits (good P X x τ h) Y A
  let R₁ := R.filter (fun a => τ < D P X x (x a.1 + a.2.1))
  let R₂ := R.filter (fun a => τ < D P X x (x a.1 + a.2.2))
  have describe : ∀ a ∈ R, a.1 ∈ Y ∧ a.2.1 ∈ A ∧ a.2.2 ∈ A ∧ a.2.1 ≠ a.2.2 ∧
      x a.1 + a.2.1 + a.2.2 = h ∧ Q P (a.2.1 + a.2.2) ≤ τ := by
    intro a ha
    obtain ⟨prod, sum⟩ := mem_filter.mp ha
    obtain ⟨hi, pp⟩ := mem_product.mp prod
    obtain ⟨off, cap⟩ := mem_filter.mp pp
    obtain ⟨hs, ht, ne⟩ := mem_offDiag.mp off
    exact ⟨hi, hs, ht, ne, by rw [add_assoc]; exact sum, cap⟩
  have h₁ : R₁.card ≤ F.card := by
    apply card_le_card_of_injOn (fun a => ((a.2.1,a.1),a.2.2))
    · intro a ha
      obtain ⟨ha', high⟩ := mem_filter.mp ha
      obtain ⟨hi, hs, ht, _, sum, _⟩ := describe a ha'
      rw [add_comm (x a.1) a.2.1] at sum high
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hs, hi⟩, high⟩, ht⟩, sum⟩
    · rintro ⟨i,s,t⟩ _ ⟨j,u,v⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      tauto
  have h₂ : R₂.card ≤ F.card := by
    apply card_le_card_of_injOn (fun a => ((a.2.2,a.1),a.2.1))
    · intro a ha
      obtain ⟨ha', high⟩ := mem_filter.mp ha
      obtain ⟨hi, hs, ht, _, sum, _⟩ := describe a ha'
      rw [add_comm (x a.1) a.2.2] at high
      have e : a.2.2 + x a.1 + a.2.1 = h := by rw [← sum]; abel
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨ht, hi⟩, high⟩, hs⟩, e⟩
    · rintro ⟨i,s,t⟩ _ ⟨j,u,v⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      tauto
  have sub : R ⊆ H ∪ (R₁ ∪ R₂) := by
    intro a ha
    obtain ⟨hi, hs, ht, ne, sum, cap⟩ := describe a ha
    by_cases h₁ : τ < D P X x (x a.1 + a.2.1)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha, h₁⟩))
    by_cases h₂ : τ < D P X x (x a.1 + a.2.2)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha, h₂⟩))
    exact mem_union_left _ (mem_hits.mpr
      ⟨hi, hs, ht, ne, sum, cap, le_of_not_gt h₁, le_of_not_gt h₂⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have aux := card_union_le R₁ R₂
  change R.card - 2*F.card ≤ H.card
  omega

theorem maximizing (ap : A ⊆ P) (yx : Y ⊆ X) (pos : 0 < τ)
    (pure : 4 * pureEnergy P ≤ τ * (A.card * (A.card-1)))
    (mixed : 8 * mixedEnergy P X x ≤ τ * (Y.card * (A.card-1))) :
    ∃ h, (∀ z, score P A X Y x τ z ≤ score P A X Y x τ h) ∧
      Y.card * (A.card * (A.card-1)) ≤ 2 * Fintype.card G * (hits (good P X x τ h) Y A).card := by
  obtain ⟨h, _, max⟩ := exists_max_image univ (score P A X Y x τ) univ_nonempty
  refine ⟨h, fun z => max z (mem_univ _), ?_⟩
  have bound := sum_le_card_nsmul _ _ _ max
  rw [card_univ, smul_eq_mul] at bound
  rw [mul_assoc]
  exact (sum_score ap yx pos pure mixed).trans
    (Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_left _ (score_le_hits P A X Y x τ h))))

end ModularGame.Sparse
