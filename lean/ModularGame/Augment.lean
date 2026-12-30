import ModularGame.Padding

/-!
# Augmenting the occurrence type

Temporary occurrences are indexed separately. The reserve embeds
unchanged into the augmented type. Every matching on the augmented
indices satisfies the multiplicity constraint for retirement.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few

variable {G I : Type*} [DecidableEq G] [DecidableEq I]
  {x : I → G} {U A E : Finset I} {w u L k B n s : ℕ} {p : Fin B → G}
  {F : Finset G}

def original (B : ℕ) (U : Finset I) := U.image (Sum.inl : I → I ⊕ Fin B)

def augmented (x : I → G) (p : Fin B → G) : I ⊕ Fin B → G := Sum.elim x p

@[simp] theorem original_count (B : ℕ) (U : Finset I) :
    (original B U).card = U.card := card_image_of_injective _ Sum.inl_injective

@[simp] theorem original_mem (B : ℕ) (U : Finset I) (i : I) :
    Sum.inl i ∈ original B U ↔ i ∈ U := by simp [original]

theorem original_diff (B : ℕ) (A E : Finset I) :
    original B A \ original B E = original B (A \ E) := by
  ext i
  cases i <;> simp [original]

theorem original_amount (x : I → G) (p : Fin B → G) (U : Finset I) (d : G) :
    amount (augmented x p) (original B U) d = amount x U d := by
  have eq : (original B U).filter (fun i => augmented x p i = d) =
      original B (U.filter (fun i => x i = d)) := by
    ext i
    rw [mem_filter]
    cases i <;> simp [original,augmented]
  unfold amount
  rw [eq,original_count]

variable [Fintype G] [AddCommGroup G]

theorem lift_robust (stable : Robust x A u k) (p : Fin B → G) :
    Robust (augmented x p) (original B A) u k := by
  intro C _ size
  let V := A.filter (fun i => Sum.inl i ∈ C)
  have sub : original B V ⊆ C := image_subset_iff.mpr (fun _ hi => (mem_filter.mp hi).2)
  have few : V.card ≤ k := by rw [← original_count B V]; exact (card_le_card sub).trans size
  have kept : (A \ V).image x ⊆ (original B A \ C).image (augmented x p) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨mem,ok⟩ := mem_sdiff.mp hi
    exact mem_image.mpr ⟨Sum.inl i,mem_sdiff.mpr ⟨(original_mem _ _ _).mpr mem,
      fun h => ok (mem_filter.mpr ⟨mem,h⟩)⟩,rfl⟩
  exact (stable V (filter_subset _ _) few).trans (card_le_card (Flow.reach_mono kept))

theorem lift_stock (stock : Stock x A E F L u w) (p : Fin B → G) :
    Stock (augmented x p) (original B A) (original B E) F L u w := by
  refine ⟨stock.large,stock.small,image_mono _ stock.seed,?_,?_,?_⟩
  · intro d hd
    rw [original_amount]
    exact stock.base d hd
  · rw [original_diff]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact stock.labels j hj
  · rw [original_diff]
    exact lift_robust stock.robust p

variable [Fintype I]

omit [AddCommGroup G] [Fintype G] [DecidableEq I] in
theorem total_amount (x : I → G) (p : Fin B → G) (d : G) :
    amount (augmented x p) univ d = amount x univ d + amount p univ d := by
  unfold amount
  rw [card_filter,card_filter,card_filter,Fintype.sum_sum_type]
  rfl

omit [AddCommGroup G] [Fintype G] in
theorem Padded.bounded (pad : Padded x univ F p n s) (S : Finset (I ⊕ Fin B)) :
    Bounded (augmented x p) (original B univ) S n (3*B+2*s) := by
  intro d
  have le := amount_mono (augmented x p) d (subset_univ S)
  rw [total_amount] at le
  unfold surplus
  rw [original_amount]
  exact (Nat.mul_le_mul_left n (by omega : amount (augmented x p) S d - amount x univ d ≤
    amount p univ d)).trans (pad.2 d)

omit [DecidableEq I] in
theorem padded_full (x : I → G) (size : Fintype.card I = Fintype.card G)
    (few : (univ.image x).card ≤ s) (B : ℕ) :
    ∃ p : Fin B → G, Padded x univ (univ.image x) p (Fintype.card G) s := by
  have np := Fintype.card_pos (α:=G)
  have : Nonempty I := Fintype.card_pos_iff.mp (by rwa [size])
  have active : (univ.image x).Nonempty := image_nonempty.mpr univ_nonempty
  have sp := (card_pos.mpr active).trans_le few
  apply padding np sp few
  have e : ∑ d ∈ univ.image x, amount x univ d = Fintype.card G := by
    unfold amount
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun i hi => mem_image_of_mem _ hi),
      card_univ,size]
  omega

end ModularGame.Retire
