import ModularGame.Reserve.Quantile
import ModularGame.Reserve.Coset
import ModularGame.Frequency

/-!
# Temporary copies and the expanded index set

Only reserved indices are substituted. Each has two versions in
the expanded index set. The left copy retains the original label.
The right copy is a fresh occurrence of a chosen temporary value.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching

variable {G I : Type*} [DecidableEq G] [DecidableEq I] {x y : I → G}
  {U A B : Finset I} {T : Finset G} {F M b : ℕ}

structure Substitution (x y : I → G) (A : Finset I) (T : Finset G) (b : ℕ) : Prop where
  chosen : ∀ i ∈ A, y i ∈ T
  same : ∀ i ∉ A, y i = x i
  bound : ∀ g, freq A y g ≤ b

theorem distribute (x : I → G) (room : A.card ≤ T.card*b) :
    ∃ y, Substitution x y A T b := by
  have enough : Fintype.card ↥A ≤ Fintype.card (↥T × Fin b) := by
    simpa [Fintype.card_prod] using room
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
  let y (i : I) := if h : i ∈ A then (f ⟨i,h⟩).1.val else x i
  let c (i : I) := if h : i ∈ A then (f ⟨i,h⟩).2.val else 0
  refine ⟨y,?_,?_,?_⟩
  · intro i hi
    rw [show y i = _ from dite_eq_left hi]
    exact (f ⟨i,hi⟩).1.property
  · exact fun i hi => dite_eq_right hi
  intro g
  let S := A.filter (fun i => y i = g)
  have old {i : I} (hi : i ∈ S) : i ∈ A := (mem_filter.mp hi).1
  have fixed {i : I} (hi : i ∈ S) : (f ⟨i,old hi⟩).1.val = g := by
    have e : y i = g := (mem_filter.mp hi).2
    simpa [y,old hi] using e
  refine (card_le_card_of_injOn (s := S) (t := range b) c ?_ ?_).trans_eq (card_range _)
  · intro i hi
    have h : i ∈ A := old hi
    simp [c,h]
  intro i hi j hj eq
  have e : (f ⟨i,old hi⟩).2.val = (f ⟨j,old hj⟩).2.val := by
    simpa [c,old hi,old hj] using eq
  exact congrArg Subtype.val (f.injective (Prod.ext
    (Subtype.ext ((fixed hi).trans (fixed hj).symm)) (Fin.ext e)))

omit [DecidableEq I] in
theorem Substitution.fresh (s : Substitution x y A T b) {g : G} (h : g ∉ T) :
    freq A y g = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  exact fun i hi e => h (e ▸ s.chosen i hi)

theorem Substitution.preserve (s : Substitution x y A T b) {g : G} (h : g ∉ T) :
    freq U y g ≤ freq U x g := by
  apply card_le_card
  intro i hi
  obtain ⟨mem,eq⟩ := mem_filter.mp hi
  by_cases a : i ∈ A
  · exact (h (eq ▸ s.chosen i a)).elim
  exact mem_filter.mpr ⟨mem,(s.same i a).symm.trans eq⟩

theorem Substitution.mass (s : Substitution x y A T b)
    (hi : ∀ g ∈ T, freq U x g ≤ M) (F : ℕ) :
    (light U x F).card ≤ (light U y F).card + A.card + T.card*M := by
  let V := light U x F
  let H := U.filter (fun i => x i ∈ T)
  have size : H.card ≤ T.card*M := by
    have h := sum_le_sum hi
    unfold freq at h
    rwa [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul] at h
  have sub : V ⊆ light U y F ∪ A ∪ H := by
    intro i hi
    obtain ⟨mem,small⟩ := mem_filter.mp hi
    by_cases inA : i ∈ A
    · exact mem_union_left _ (mem_union_right _ inA)
    by_cases inT : x i ∈ T
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,inT⟩)
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem,by rw [s.same i inA]; exact (s.preserve inT).trans small⟩))
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) size))

def expand (A : Finset I) (i : I) : I ⊕ I := if i ∈ A then .inr i else .inl i

theorem expand_left (A : Finset I) :
    Function.LeftInverse (Sum.elim id id) (expand A) := by
  intro i
  simp [expand]
  split <;> rfl

theorem Substitution.expanded (s : Substitution x y A T b) (i : I) :
    Sum.elim x y (expand A i) = y i := by
  by_cases h : i ∈ A
  · simp [expand,h]
  · simp [expand,h,s.same i h]

omit [DecidableEq G] [DecidableEq I] in
theorem split_filter (U A : Finset I) (p : I ⊕ I → Prop) [DecidablePred p] :
    ((U.disjSum A).filter p).card = (U.filter (fun i => p (.inl i))).card +
      (A.filter (fun i => p (.inr i))).card := by
  rw [card_filter,sum_disjSum,card_filter,card_filter]

omit [DecidableEq I] in
theorem Substitution.excess (s : Substitution x y A T b) {S : Finset (I ⊕ I)}
    (sub : S ⊆ U.disjSum A) (g : G) :
    freq S (Sum.elim x y) g ≤ freq U x g + b ∧
    (g ∉ T → freq S (Sum.elim x y) g ≤ freq U x g) := by
  have cnt : freq S (Sum.elim x y) g ≤ freq U x g + freq A y g := by
    exact (freq_mono sub _ _).trans_eq (split_filter _ _ (fun i => Sum.elim x y i = g))
  exact ⟨cnt.trans (Nat.add_le_add_left (s.bound g) _),fun ng => by
    rwa [s.fresh ng,add_zero] at cnt⟩

variable [AddCommGroup G] {Q : Matching I G}

def lifted (A : Finset I) (Q : Matching I G) : Matching (I ⊕ I) G :=
  ⟨Q.used.image (expand A),Sum.elim Q.src Q.src⟩

theorem Substitution.lift_valid (s : Substitution x y A T b) (ok : Q.Valid y) :
    (lifted A Q).Valid (Sum.elim x y) := by
  have src (i : I) : (lifted A Q).src (expand A i) = Q.src i := by
    by_cases h : i ∈ A <;> simp [lifted,expand,h]
  have dest (i : I) : (lifted A Q).dest (Sum.elim x y) (expand A i) = Q.dest y i := by
    rw [Matching.dest,src,s.expanded]
    rfl
  constructor
  · intro i hi j hj eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [src,src] at eq
    exact congrArg _ (ok.left hu hv eq)
  · intro i hi j hj eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [dest,dest] at eq
    exact congrArg _ (ok.right hu hv eq)

omit [DecidableEq G] [AddCommGroup G] in
theorem lift_parts (Q : Matching I G) (A : Finset I) (used : Q.used ⊆ U) :
    (lifted A Q).used ⊆ U.disjSum A ∧
    Disjoint (lifted A Q).used (A.image Sum.inl) ∧ (lifted A Q).used.card = Q.used.card := by
  refine ⟨?_,?_,card_image_of_injective _ (expand_left A).injective⟩
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    by_cases h : u ∈ A <;> simp [expand,h,used hu]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,e⟩ := mem_image.mp hj
    by_cases h : u ∈ A
    · simp [expand,h] at e
    · simp [expand,h] at e
      exact h (e ▸ hv)

end ModularGame.Reserve
