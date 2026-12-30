import ModularGame.SparseScore
import ModularGame.Prepare
import ModularGame.Batch

/-!
# Disjoint extraction under simultaneous energy bounds
-/
open Finset
noncomputable section
namespace ModularGame.Sparse
open Energy
variable {I G : Type*} [DecidableEq G] [AddCommGroup G]
  {P A : Finset G} {X Y : Finset I} {x : I → G} {τ m b : ℕ} {h : G}

omit [AddCommGroup G] in
private theorem controlled_fiber {T U : Type*} {S : Finset T} (R : Finset U)
    (f : U → G) (z : G) (g : T → U) (inj : Set.InjOn g ↑S)
    (maps : ∀ a ∈ S, g a ∈ R ∧ f (g a) = z ∧ freq R f z ≤ τ) : S.card ≤ τ := by
  by_cases ne : S.Nonempty
  · obtain ⟨a, ha⟩ := ne
    refine le_trans ?_ (maps a ha).2.2
    exact card_le_card_of_injOn g (fun t ht =>
      mem_filter.mpr ⟨(maps t ht).1, (maps t ht).2.1⟩) inj
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    exact Nat.zero_le _

theorem first_degree (ap : A ⊆ P) (yx : Y ⊆ X) (s : G) :
    ((hits (good P X x τ h) Y A).filter (fun a => a.2.1 = s)).card ≤ τ := by
  apply controlled_fiber (P ×ˢ X) (key id x) (h-s) (fun a => (a.2.2,a.1))
  · intro a ha b hb eq
    exact Prod.ext (congrArg Prod.snd eq)
      (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) (congrArg (fun q : G × I => q.1) eq))
  intro a ha
  obtain ⟨ha', eq⟩ := mem_filter.mp ha
  obtain ⟨hi, _, ht, _, sum, _, _, cap⟩ := mem_hits.mp ha'
  have e : x a.1 + a.2.2 = h-s := by rw [← sum, ← eq]; abel
  refine ⟨mem_product.mpr ⟨ap ht, yx hi⟩, ?_, ?_⟩
  · change a.2.2 + x a.1 = _
    rw [add_comm, e]
  · rw [e, D_eq] at cap
    exact cap

theorem second_degree (ap : A ⊆ P) (yx : Y ⊆ X) (t : G) :
    ((hits (good P X x τ h) Y A).filter (fun a => a.2.2 = t)).card ≤ τ := by
  apply controlled_fiber (P ×ˢ X) (key id x) (h-t) (fun a => (a.2.1,a.1))
  · intro a ha b hb eq
    exact Prod.ext (congrArg Prod.snd eq)
      (Prod.ext (congrArg (fun q : G × I => q.1) eq) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  intro a ha
  obtain ⟨ha', eq⟩ := mem_filter.mp ha
  obtain ⟨hi, hs, _, _, sum, _, cap, _⟩ := mem_hits.mp ha'
  have e : x a.1 + a.2.1 = h-t := by rw [← sum, ← eq]; abel
  refine ⟨mem_product.mpr ⟨ap hs, yx hi⟩, ?_, ?_⟩
  · change a.2.1 + x a.1 = _
    rw [add_comm, e]
  · rw [e, D_eq] at cap
    exact cap

theorem index_degree [DecidableEq I] (ap : A ⊆ P) (i : I) :
    ((hits (good P X x τ h) Y A).filter (fun a => a.1 = i)).card ≤ τ := by
  apply controlled_fiber (P ×ˢ P) (key id id) (h-x i) Prod.snd
  · intro a ha b hb eq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  intro a ha
  obtain ⟨ha', eq⟩ := mem_filter.mp ha
  obtain ⟨_, hs, ht, _, sum, cap, _⟩ := mem_hits.mp ha'
  have e : a.2.1 + a.2.2 = h-x i := by rw [← sum, ← eq]; abel
  rw [e, Q_eq] at cap
  exact ⟨mem_product.mpr ⟨ap hs, ap ht⟩, e, cap⟩

theorem count [DecidableEq I] {B : Finset (Triple I G)}
    (scan : Scan (good P X x τ h) Y A B) (ap : A ⊆ P) (yx : Y ⊆ X) :
    (hits (good P X x τ h) Y A).card ≤ 5 * τ * B.card :=
  scan.count_by_degree (index_degree ap) (first_degree ap yx) (second_degree ap yx)

variable [Fintype G]

/-- A fixed safe cap avoids divisions in the proof. Any smaller cap satisfying
the same two lower bounds can also be used. -/
theorem threshold (pure : pureEnergy P ≤ 104 * b * m^2)
    (mixed : mixedEnergy P X x ≤ 49 * b * m * X.card)
    (many : m ≤ 3*A.card) (two : 2 ≤ A.card) (half : X.card ≤ 2*Y.card) :
    4 * pureEnergy P ≤ (8192*b) * (A.card * (A.card-1)) ∧
    8 * mixedEnergy P X x ≤ (8192*b) * (Y.card * (A.card-1)) := by
  have sm : m ≤ 6*(A.card-1) := by omega
  constructor
  · calc
      _ ≤ 4 * (104 * b * m^2) := Nat.mul_le_mul_left _ pure
      _ ≤ 4 * (104 * b * (3*A.card * (6*(A.card-1)))) := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul many sm))
      _ = 7488 * (b * (A.card * (A.card-1))) := by ring
      _ ≤ _ := by rw [mul_assoc 8192]; exact Nat.mul_le_mul_right _ (by decide)
  · calc
      _ ≤ 8 * (49 * b * m * X.card) := Nat.mul_le_mul_left _ mixed
      _ ≤ 8 * (49 * b * (6*(A.card-1)) * (2*Y.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ sm) half)
      _ = 4704 * (b * (Y.card * (A.card-1))) := by ring
      _ ≤ _ := by rw [mul_assoc 8192]; exact Nat.mul_le_mul_right _ (by decide)

variable [DecidableEq I]

/-- At the maximizer of the clipped score, one greedy scan extracts a
common reflection. The constant 2949120 is 36·2·5·8192. -/
theorem extract (scale : Scale m b X x) (ap : A ⊆ P) (yx : Y ⊆ X)
    (pure : pureEnergy P ≤ 104 * b * m^2)
    (mixed : mixedEnergy P X x ≤ 49 * b * m * X.card)
    (many : m ≤ 3*A.card) (two : 2 ≤ A.card) (half : X.card ≤ 2*Y.card) :
    ∃ (h : G) (B : Finset (Triple I G)),
      (∀ z, score P A X Y x (8192*b) z ≤ score P A X Y x (8192*b) h) ∧
      Scan (good P X x (8192*b) h) Y A B ∧
      X.card * m^2 ≤ 2949120 * Fintype.card G * b * B.card := by
  obtain ⟨ep, em⟩ := threshold pure mixed many two half
  have pos := scale.pb
  obtain ⟨h, best, large⟩ := maximizing ap yx (by positivity) ep em
  obtain ⟨B, scan⟩ := scan_exists (good P X x (8192*b) h) Y A
  refine ⟨h, B, best, scan, ?_⟩
  calc
    _ ≤ 2*Y.card * (3*A.card * (6*(A.card-1))) := by
      rw [sq]
      exact Nat.mul_le_mul half (Nat.mul_le_mul many (by omega))
    _ = 36 * (Y.card * (A.card * (A.card-1))) := by ring
    _ ≤ 36 * (2 * Fintype.card G * (5 * (8192*b) * B.card)) :=
      Nat.mul_le_mul_left _ (large.trans (Nat.mul_le_mul_left _ (count scan ap yx)))
    _ = _ := by ring

end ModularGame.Sparse
