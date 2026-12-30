import ModularGame.Template.Records

/-!
# Counting shared internal vertices and starts

For two fixed starts the number of common shifts is bounded by the
overlap of the unused destinations. The bound for a translate of
the entire first-label pool pays for all choices of the other label.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open ModularGame.Append

variable {G I J : Type*} [DecidableEq G] [AddCommGroup G]
  {R X : Finset G} {E : Finset J} {w : J → G} {C : J → J → Prop} {K : ℕ}

theorem point_limit (bound : Append.limit R X K) (xp : X.Nonempty) (v : G) :
    overlap0 R v ≤ K := by
  obtain ⟨x,hx⟩ := xp
  have h := (single_le_sum (f:=fun y => overlap0 R (v-x+y))
    (fun _ _ => Nat.zero_le _) hx).trans (bound (v-x))
  rwa [sub_add_cancel] at h

variable [Fintype G]

theorem overlap_bill (ne : ∀ a b, C a b → w a ≠ w b)
    (bound : ∀ a ∈ E, (∑ b ∈ adjacent C E a, overlap0 R (w a-w b)) ≤ K) :
    ∑ h, bill C (onAxis E w R h) ≤ E.card*K := by
  let hit (a b : J) (h : G) := h-w a ∈ R ∧ h-w b ∈ R
  have line (h : G) : bill C (onAxis E w R h) =
      ∑ a ∈ E, ∑ b ∈ adjacent C E a, if hit a b h then 1 else 0 := by
    rw [bill_ite,onAxis,sum_filter]
    apply sum_congr rfl
    intro a _
    rw [adjacent,sum_filter,sum_filter]
    by_cases h1 : h-w a ∈ R
    · rw [ite_eq_left h1]
      apply sum_congr rfl
      intro b _
      unfold hit
      split_ifs <;> first | rfl | grind
    rw [ite_eq_right h1]
    simp [hit,h1]
  simp only [line]
  rw [sum_comm]
  apply sum_le_card_nsmul
  intro a ha
  rw [sum_comm]
  apply le_trans _ (bound a ha)
  apply sum_le_sum
  intro b hb
  have diff := ne a b (mem_adjacent.mp hb).2
  rw [sum_boole,Nat.cast_id,overlap0,ite_eq_right (sub_ne_zero.mpr diff)]
  apply le_trans _ (Endpoints.simultaneous_pair (Subset.refl R) (w a) (w b) univ)
  apply card_le_card
  intro h hh
  have e := (mem_filter.mp hh).2
  exact mem_filter.mpr ⟨mem_univ _,mem_offDiag.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,e.1⟩,mem_filter.mpr ⟨mem_univ _,e.2⟩,diff⟩⟩

variable [Fintype I] {σ : Equiv.Perm G}
  {A : Finset (Core I G)} {V : Core I G → Finset G} {F : Finset (Rec I G)} {d : ℕ}

def Through (A : Finset (Core I G)) (V : Core I G → Finset G) (d : ℕ) :=
  ∀ v, (A.filter (fun a => v ∈ V a)).card ≤ Fintype.card I*d

def cross (A : Finset (Core I G)) (V : Core I G → Finset G) (a : Core I G) :=
  (V a).biUnion fun v => A.filter fun b => v ∈ V b

omit [Fintype G] [AddCommGroup G] in
theorem cross_count (bound : Through A V d)
    {a : Core I G} (size : (V a).card ≤ d) :
    (cross A V a).card ≤ d*(Fintype.card I*d) := by
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  exact sum_le_card_nsmul _ _ _ (fun v _ => bound v)

theorem core_bill (inside : F ⊆ A ×ˢ X) (size : ∀ a ∈ A, (V a).card ≤ d)
    (through : Through A V d) (bound : Append.limit R X K) (σ : Equiv.Perm G) :
    ∑ h, bill (coreHit σ V) (onAxis F (start σ) R h) ≤
      F.card * (d*(Fintype.card I*d)*K) := by
  apply overlap_bill (fun _ _ h => h.1)
  intro a ha
  let B := cross A V a.1
  have cap := cross_count through (size a.1 (mem_product.mp (inside ha)).1)
  have sub : adjacent (coreHit σ V) F a ⊆ B ×ˢ X := by
    intro b hb
    obtain ⟨mem,_,bad⟩ := mem_adjacent.mp hb
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp bad
    obtain ⟨old,first⟩ := mem_product.mp (inside mem)
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨old,hw⟩⟩,first⟩
  apply (sum_le_sum_of_subset sub).trans
  rw [sum_product]
  apply le_trans _ (Nat.mul_le_mul_right K cap)
  apply sum_le_card_nsmul
  intro b _
  apply le_trans _ (bound (start σ a-σ b.2))
  apply sum_le_sum
  intro x _
  change overlap0 R (start σ a-(σ b.2-x)) ≤ _
  rw [sub_sub_eq_add_sub,add_sub_right_comm]

theorem before_bill (inside : F ⊆ A ×ˢ X) (size : ∀ a ∈ A, (V a).card ≤ d)
    (bound : Append.limit R X K) (xp : X.Nonempty) (σ : Equiv.Perm G) :
    ∑ h, bill (beforeHit σ V) (onAxis F (start σ) R h) ≤
      F.card * (d*(Fintype.card I*X.card)*K) := by
  apply overlap_bill (fun _ _ h => h.1)
  intro a ha
  have sub : adjacent (beforeHit σ V) F a ⊆
      (V a.1).biUnion (fun v => F.filter (fun b => start σ b = v)) := by
    intro b hb
    obtain ⟨mem,_,good⟩ := mem_adjacent.mp hb
    exact mem_biUnion.mpr ⟨_,good,mem_filter.mpr ⟨mem,rfl⟩⟩
  have cap := (card_le_card sub).trans card_biUnion_le
  have le : (adjacent (beforeHit σ V) F a).card ≤ d*(Fintype.card I*X.card) := by
    apply cap.trans
    apply le_trans _ (Nat.mul_le_mul_right _ (size a.1 (mem_product.mp (inside ha)).1))
    exact sum_le_card_nsmul _ _ _ (fun v _ => start_cap inside σ v)
  apply le_trans _ (Nat.mul_le_mul_right K le)
  exact sum_le_card_nsmul _ _ _ (fun b _ => point_limit bound xp _)

end ModularGame.Template
