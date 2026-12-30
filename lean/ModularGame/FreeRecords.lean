import ModularGame.TwoStep

/-!
# Immediate placements using current free records

Take any maximal set of pairs with all three projections injective.
Each chosen pair accounts for at most |X| + 2|T| candidates.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Prune

variable {J G : Type*} [DecidableEq G] [DecidableEq J]
  {A W : Finset J} {f g h : J → G} {B : ℕ}

theorem extend_inj (inj : Set.InjOn f ↑W) {j : J} (fresh : f j ∉ W.image f) :
    Set.InjOn f ↑(insert j W) := by
  have ne : j ∉ (↑W : Set J) := fun hj => fresh (mem_image_of_mem f hj)
  rw [coe_insert,Set.injOn_insert ne]
  exact ⟨inj,fun e => fresh (mem_image.mpr e)⟩

omit [DecidableEq J] in
theorem hit_bound (cap : ∀ v, freq A f v ≤ B) (W : Finset J) :
    (hits A f (W.image f)).card ≤ W.card*B := by
  rw [hits_count]
  have h := sum_le_card_nsmul (W.image f) (freq A f) _ (fun v _ => cap v)
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ card_image_le)

theorem maximal (A : Finset J) (f g h : J → G) :
    ∃ W ⊆ A, Set.InjOn f ↑W ∧ Set.InjOn g ↑W ∧ Set.InjOn h ↑W ∧
      A ⊆ hits A f (W.image f) ∪ hits A g (W.image g) ∪ hits A h (W.image h) := by
  classical
  let V := A.powerset.filter fun W : Finset J => Set.InjOn f ↑W ∧ Set.InjOn g ↑W ∧ Set.InjOn h ↑W
  have ne : V.Nonempty := ⟨∅,by simp [V]⟩
  obtain ⟨W,hw,best⟩ := exists_max_image V Finset.card ne
  obtain ⟨sub,fi,gi,hi⟩ := mem_filter.mp hw
  have inside := mem_powerset.mp sub
  refine ⟨W,inside,fi,gi,hi,?_⟩
  intro j hj
  by_cases a : f j ∈ W.image f
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,a⟩))
  by_cases b : g j ∈ W.image g
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,b⟩))
  by_cases c : h j ∈ W.image h
  · exact mem_union_right _ (mem_filter.mpr ⟨hj,c⟩)
  have improve := best (insert j W) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hj inside),extend_inj fi a,extend_inj gi b,extend_inj hi c⟩)
  rw [card_insert_of_notMem (fun e => a (mem_image_of_mem f e))] at improve
  omega

variable {T X P : Finset G} {k : ℕ} [AddCommGroup G]

def finish (p : G × G) := p.1 + p.2

theorem immediate {A : Finset (G × G)} (sub : A ⊆ T ×ˢ X) (lx : T.card ≤ X.card)
    (xp : 0 < X.card) (many : k*X.card ≤ 4*A.card) :
    ∃ W ⊆ A, Set.InjOn Prod.fst (↑W : Set (G × G)) ∧ Set.InjOn Prod.snd (↑W : Set (G × G)) ∧
      Set.InjOn (finish (G:=G)) ↑W ∧ k ≤ 12*W.card := by
  have left (v : G) : freq A Prod.fst v ≤ X.card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ hp => (mem_product.mp (sub (mem_filter.mp hp).1)).2
    · exact fun _ hp _ hq eq => Prod.ext
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have right (v : G) : freq A Prod.snd v ≤ X.card := by
    apply le_trans _ lx
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_product.mp (sub (mem_filter.mp hp).1)).1
    · exact fun _ hp _ hq eq => Prod.ext eq
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have endCap (v : G) : freq A finish v ≤ X.card := by
    apply le_trans _ lx
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_product.mp (sub (mem_filter.mp hp).1)).1
    · intro p hp q hq eq
      have e : finish p = finish q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      rw [finish,finish,eq] at e
      exact Prod.ext eq (add_left_cancel e)
  obtain ⟨W,inside,a,b,c,cover⟩ := maximal A Prod.fst Prod.snd finish
  refine ⟨W,inside,a,b,c,?_⟩
  have size := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (hit_bound left W) (hit_bound right W))) (hit_bound endCap W)))
  apply Nat.le_of_mul_le_mul_right _ xp
  linarith

end ModularGame.Many
