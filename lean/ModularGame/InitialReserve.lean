import ModularGame.Frequent

/-!
# Initial reserve or concentration

Starting only from a support bound, either there is a small reserve
satisfying Stock or all but a controlled number of occurrences lie
among 2L values or in a coset of a subgroup of order less than u.
-/
open Finset
noncomputable section
namespace ModularGame.Few

variable {G I : Type*} [DecidableEq G] [DecidableEq I]
  {F : Finset G} {x : I → G} {U A B : Finset I} {w u L k : ℕ}

theorem baseline (enough : ∀ a ∈ F, k ≤ amount x U a) :
    ∃ B ⊆ U.filter (fun i => x i ∈ F), B.card = F.card * k ∧
      ∀ a ∈ F, k ≤ amount x B a := by
  have pieces (a : G) : ∃ T : Finset I,
      a ∈ F → T ⊆ U.filter (fun i => x i = a) ∧ T.card = k := by
    by_cases h : a ∈ F
    · obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (enough a h)
      exact ⟨T,fun _ => ⟨sub,sz⟩⟩
    · exact ⟨∅,fun e => (h e).elim⟩
  choose T spec using pieces
  have apart : (↑F : Set G).PairwiseDisjoint T := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun i hi hj => ne
      ((mem_filter.mp ((spec a ha).1 hi)).2.symm.trans (mem_filter.mp ((spec b hb).1 hj)).2)
  refine ⟨F.biUnion T,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,hit⟩ := mem_biUnion.mp hi
    obtain ⟨mem,eq⟩ := mem_filter.mp ((spec a ha).1 hit)
    exact mem_filter.mpr ⟨mem,eq.symm ▸ ha⟩
  · rw [card_biUnion apart,sum_const_nat (fun a ha => (spec a ha).2)]
  · intro a ha
    rw [← (spec a ha).2]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,hi⟩,(mem_filter.mp ((spec a ha).1 hi)).2⟩

def reserveCap (u w : ℕ) := 2*(4*budget u w + u) + 2*w*(budget u w+1)

theorem baseline_bounds (wp : 0 < w) (kp : 0 < k) (ku : k ≤ u) :
    u ≤ k * (2*threshold u w k) ∧ k * (2*threshold u w k) ≤ 2*(4*budget u w+u) := by
  have a : 1*u ≤ w^11*u := Nat.mul_le_mul_right u (pow_pos wp 11)
  have size := ceil_lower kp (4*budget u w)
  have le := ceil_upper (4*budget u w) k
  unfold threshold budget at *
  constructor <;> linarith

variable [AddCommGroup G] [Fintype G]

def Concentrated (x : I → G) (U : Finset I) (L u w : ℕ) :=
  ∃ V ⊆ U, U.card ≤ V.card + outside u w + reserveCap u w ∧
    ((V.image x).card ≤ 2*L ∨
      ∃ (a : G) (K : AddSubgroup G), Nat.card K < u ∧ ∀ i ∈ V, x i-a ∈ K)

def Supplied (x : I → G) (U : Finset I) (L u w : ℕ) :=
  ∃ A ⊆ U, u ≤ A.card ∧ A.card ≤ reserveCap u w ∧
    ∃ B F, Stock x A B F L u w

theorem distribute (big : Fintype.card G < 2^w) (wp : 0 < w) (lp : 0 < L)
    (many : 2*L ≤ F.card) (few : F.card ≤ u)
    (mass : U.card ≤ (U.filter (fun i => x i ∈ F)).card + outside u w)
    (enough : ∀ a ∈ F, 2 * threshold u w F.card ≤ amount x U a) :
    Concentrated x U L u w ∨ Supplied x U L u w := by
  let V := U.filter (fun i => x i ∈ F)
  obtain ⟨B,seed,count,base⟩ := baseline enough
  obtain ⟨lower,upper⟩ := baseline_bounds wp (by omega : 0 < F.card) few
  have lo : u ≤ B.card := by rwa [count]
  have hi : B.card ≤ 2*(4*budget u w+u) := by rwa [count]
  have sub : V ⊆ U := filter_subset _ _
  rcases robust_or_small big x (V \ B) u (budget u w) with
    ⟨Y,inside,size,small⟩ | ⟨E,inside,size,robust⟩
  · refine Or.inl ⟨Y,(inside.trans sdiff_subset).trans sub,?_,Or.inr (coset small)⟩
    have e : (V \ B).card + B.card = V.card := card_sdiff_add_card_eq_card seed
    change U.card ≤ V.card + outside u w at mass
    unfold reserveCap
    omega
  · have dis : Disjoint B E :=
      disjoint_left.mpr fun _ hb he => (mem_sdiff.mp (inside he)).2 hb
    have diff : (B ∪ E) \ B = E := by
      ext i
      have ne : i ∈ B → i ∈ E → False := fun hb => disjoint_left.mp dis hb
      simp only [mem_sdiff,mem_union]
      tauto
    refine Or.inr ⟨B ∪ E,union_subset (seed.trans sub) ((inside.trans sdiff_subset).trans sub),
      lo.trans (card_le_card subset_union_left),?_,B,F,many,few,subset_union_left,base,?_,?_⟩
    · exact (card_union_le _ _).trans (Nat.add_le_add hi size)
    · rw [diff]
      exact fun _ he => (mem_filter.mp (mem_sdiff.mp (inside he)).1).2
    · rwa [diff]

theorem initial_reserve (x : I → G) (U : Finset I)
    (big : Fintype.card G < 2^w) (wp : 0 < w) (lp : 0 < L)
    (few : (U.image x).card ≤ u) (small : u ≤ 2^w) :
    Concentrated x U L u w ∨ Supplied x U L u w := by
  obtain ⟨k,good,tail⟩ := pick x U u w L
  have mass := outside_few few small wp tail
  rcases good with eq | ⟨lo,hi,pay⟩
  · apply Or.inl
    refine ⟨_,filter_subset _ _,mass.trans (Nat.le_add_right _ _),Or.inl ?_⟩
    have sub : (U.filter (fun i => x i ∈ top x U k)).image x ⊆ top x U k :=
      image_subset_iff.mpr (fun _ hi => (mem_filter.mp hi).2)
    exact (card_le_card sub).trans ((top_card _ _ _).le.trans ((min_le_left _ _).trans eq.le))
  · have sz : (top x U k).card = k := by rw [top_card,min_eq_left hi]
    apply distribute big wp lp (by rwa [sz]) (by rw [sz]; exact hi.trans few) mass
    rw [sz]
    exact pay

end ModularGame.Few
