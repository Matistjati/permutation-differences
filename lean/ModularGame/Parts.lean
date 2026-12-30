import ModularGame.DensePairs

/-!
# Part queries in a dense batch

The argument uses only disjointness and coverage of the spans. Their
representation by intervals is relevant to the query implementation.
-/
open Finset
noncomputable section
namespace ModularGame.Dense
variable {J G : Type*} [DecidableEq G] [AddCommGroup G]
  {S T : Finset G} {F : Finset J} {I : J → Finset G} {w : G}

def reflected (w : G) (I : Finset G) := I.image (fun i => w-i)

def localPairs (S : Finset G) (w : G) (I : Finset G) :=
  (available S w).filter (fun a => a.1 ∈ I)

def forbidden (T : Finset G) (w : G) (I : Finset G) :=
  (T ∩ I).card + (T ∩ reflected w I).card

omit [AddCommGroup G] in
private theorem span_sum (dis : (↑F : Set J).PairwiseDisjoint I) (T : Finset G) :
    ∑ j ∈ F, (T ∩ I j).card ≤ T.card := by
  have hd : (↑F : Set J).PairwiseDisjoint (fun j => T ∩ I j) := by
    intro i hi j hj ne
    exact Disjoint.mono inter_subset_right inter_subset_right (dis hi hj ne)
  rw [← card_biUnion hd]
  apply card_le_card
  intro u hu
  obtain ⟨_,_,a⟩ := mem_biUnion.mp hu
  exact (mem_inter.mp a).1

theorem forbidden_sum (dis : (↑F : Set J).PairwiseDisjoint I) (T : Finset G) (w : G) :
    ∑ j ∈ F, forbidden T w (I j) ≤ 2*T.card := by
  have hd : (↑F : Set J).PairwiseDisjoint (fun j => reflected w (I j)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,e⟩ := mem_image.mp hv
    exact disjoint_left.mp (dis hi hj ne) ha ((sub_right_inj.mp e) ▸ hb)
  unfold forbidden
  rw [sum_add_distrib,two_mul]
  exact Nat.add_le_add (span_sum dis T) (span_sum hd T)

theorem part_count (dis : (↑F : Set J).PairwiseDisjoint I)
    (cover : ∀ s ∈ S, ∃ j ∈ F, s ∈ I j) (w : G) :
    ∑ j ∈ F, (localPairs S w (I j)).card = multiplicity S w := by
  classical
  have hd : (↑F : Set J).PairwiseDisjoint (fun j => localPairs S w (I j)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp (dis hi hj ne) (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have eq : F.biUnion (fun j => localPairs S w (I j)) = available S w := by
    ext a
    constructor
    · intro ha
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hj).1
    · intro ha
      obtain ⟨j,hj,mem⟩ := cover _ (mem_available.mp ha).1
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ha,mem⟩⟩
  rw [← card_biUnion hd,eq]
  rfl

theorem sufficient (I : Finset G) (enough : forbidden T w I < (localPairs S w I).card) :
    ∃ p ∈ localPairs S w I, p.1 ∉ T ∧ p.2 ∉ T := by
  by_contra! h
  have sums (p : G × G) (hp : p ∈ localPairs S w I) : p.1+p.2=w :=
    (mem_available.mp (mem_filter.mp hp).1).2.2.2
  refine (not_le_of_gt enough) (avoid_bound sums ?_)
  intro p hp
  have left := (mem_filter.mp hp).2
  by_cases used : p.1 ∈ T
  · exact .inl (mem_inter.mpr ⟨used,left⟩)
  · exact .inr (mem_inter.mpr ⟨h p hp used,
      mem_image.mpr ⟨p.1,left,by rw [← sums p hp]; abel⟩⟩)

/-- The table test finds a part in which scanning for a surviving
ordered pair is guaranteed to succeed. -/
theorem part_query (dis : (↑F : Set J).PairwiseDisjoint I)
    (cover : ∀ s ∈ S, ∃ j ∈ F, s ∈ I j) (enough : 2*T.card < multiplicity S w) :
    ∃ j ∈ F, forbidden T w (I j) < (localPairs S w (I j)).card ∧
      ∃ p ∈ localPairs S w (I j), p.1 ∉ T ∧ p.2 ∉ T := by
  have pick : ∃ j ∈ F, forbidden T w (I j) < (localPairs S w (I j)).card := by
    by_contra! h
    exact (not_le_of_gt enough) ((part_count dis cover w).ge.trans
      ((sum_le_sum h).trans (forbidden_sum dis T w)))
  obtain ⟨j,hj,low⟩ := pick
  exact ⟨j,hj,low,sufficient (I j) low⟩

end ModularGame.Dense
