import ModularGame.OfferFamily

/-!
# Realizing at least half the proposals using actual input occurrences

The consumed indices are exactly the replacement occurrences of every
selected walk, and the final occurrences of the walks kept at closing.
Reindexing the two-reflection output preserves every active source.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype G]
  {M N : Matching I G} {x : I → G} {h k u w : G} {i : I} {z : ℕ}
  {S T : Finset G} {X : Finset I} {p : G → Offer I G}

theorem Chosen.restrict (a : Chosen M x h k X p S) (sub : T ⊆ S) :
    Chosen M x h k X p T :=
  ⟨a.dis,fun w hw => a.ready w (sub hw),
    fun _ hu _ hw => a.apart (sub hu) (sub hw),
    fun _ hu _ hw => a.distinct (sub hu) (sub hw),
    fun w hw => a.holes w (sub hw),
    fun u hu w hw => a.avoid u (sub hu) w (sub hw)⟩

theorem Chosen.apart_steps (a : Chosen M x h k X p S) :
    (↑S : Set G).PairwiseDisjoint (fun w => (p w).steps.toFinset) := by
  intro u hu w hw ne
  apply disjoint_left.mpr
  intro i left right
  exact ne (a.vertex hu hw ((p u).site_mem M (List.mem_toFinset.mp left))
    ((p w).site_mem M (List.mem_toFinset.mp right)))

theorem Chosen.trail (a : Chosen M x h k X p S) :
    ∑ w ∈ S, (p w).steps.length = (usedSlots p S).card := by
  rw [usedSlots,card_biUnion a.apart_steps]
  exact sum_congr rfl fun w hw => (List.toFinset_card_of_nodup (a.ready w hw).simple).symm

def consumed (p : G → Offer I G) (S T : Finset G) :=
  (usedSlots p S).image (assign p S) ∪ closing p T

theorem Chosen.consume (a : Chosen M x h k X p S) (sub : T ⊆ S) :
    consumed p S T ⊆ X := by
  intro i hi
  rcases mem_union.mp hi with step | last
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp step
    exact a.replaced hj
  obtain ⟨w,hw,rfl⟩ := mem_image.mp last
  exact (a.ready w (sub hw)).fresh (p w).final_mem

theorem Chosen.consumption (a : Chosen M x h k X p S) (sub : T ⊆ S) :
    (consumed p S T).card = (usedSlots p S).card + T.card := by
  have dis : Disjoint ((usedSlots p S).image (assign p S)) (closing p T) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact a.image_away sub hj (mem_union_right _ he)
  have last : (closing p T).card = T.card := by
    apply card_image_iff.mpr
    intro u hu w hw eq
    change (p u).final = (p w).final at eq
    exact a.index (sub hu) (sub hw) (p u).final_mem (eq.symm ▸ (p w).final_mem)
  rw [consumed,card_union_of_disjoint dis,card_image_iff.mpr a.inj_replaced,last]

structure Gain (M N : Matching I G) (x : I → G) (h k : G) (X : Finset I)
    (p : G → Offer I G) (S T : Finset G) (z : ℕ) : Prop where
  chosen : Chosen M x h k X p S
  sub : T ⊆ S
  size : S.card ≤ 2*T.card
  valid : N.Valid x
  old : usedSlots p S ⊆ M.used
  new : consumed p S T ⊆ X
  slots : N.used = (M.used \ usedSlots p S) ∪ consumed p S T
  count : N.used.card = M.used.card + T.card
  replaced : ∑ w ∈ S, (p w).steps.length = (usedSlots p S).card
  labels : (consumed p S T).card = (usedSlots p S).card + T.card
  work : z ≤ 3*M.used.card
  run : ∃ F, Execution M F x (x ∘ assign p S) h k
    (proposals p k S) (proposals p k T) (fromPoint p k) (via p k) z ∧
    F.Valid (x ∘ assign p S) ∧ N.used = F.used.image (assign p S) ∧
      ∀ i ∈ F.used, N.src (assign p S i) = F.src i

theorem Chosen.realize [Nonempty I] (a : Chosen M x h k X p S) (ok : M.Valid x) :
    ∃ T N z, Gain M N x h k X p S T z := by
  obtain ⟨D,inside,half,F,z,run,good,used,size,work⟩ := two_reflections a.family ok
  obtain ⟨T,sub,rfl⟩ := subfamily inside
  have slots : indices (proposals p k T) = closing p T := by
    rw [indices,proposals,image_image]
    rfl
  have count (U : Finset G) : (proposals p k U).card = U.card :=
    card_image_of_injective _ (encoding p k)
  rw [count,count] at half
  rw [count] at size
  rw [slots] at used
  obtain ⟨N,valid,same,card,src⟩ := a.transfer sub good used
  refine ⟨T,N,z,a,sub,half,valid,a.sub,a.consume sub,?_,card.trans size,
    a.trail,a.consumption sub,work,F,run,good,?_,src⟩
  · rw [same,consumed,union_assoc]
  · rw [used,a.slots sub,same]

/-- Reindexing is a bijection of active occurrences preserving both
endpoints of every arc of the two-reflection output. -/
theorem Gain.reindex (g : Gain M N x h k X p S T z) :
    ∃ F, Execution M F x (x ∘ assign p S) h k
      (proposals p k S) (proposals p k T) (fromPoint p k) (via p k) z ∧
      Set.BijOn (assign p S) ↑F.used ↑N.used ∧
      ∀ i ∈ F.used, N.src (assign p S i) = F.src i ∧
        N.dest x (assign p S i) = F.dest (x ∘ assign p S) i := by
  obtain ⟨F,run,ok,used,src⟩ := g.run
  refine ⟨F,run,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [used]
    exact mem_image_of_mem _ hi
  · intro i hi j hj eq
    apply ok.left hi hj
    rw [← src i hi,← src j hj,eq]
  · rw [used,coe_image]
    exact Set.Subset.rfl
  intro i hi
  exact ⟨src i hi,by rw [Matching.dest,Matching.dest,src i hi]; rfl⟩

theorem Gain.consumption_bound (g : Gain M N x h k X p S T z) {b : ℕ}
    (short : ∀ w ∈ S, (p w).steps.length+1 ≤ b) :
    (consumed p S T).card ≤ S.card*b := by
  have sum := sum_le_sum short
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,g.replaced] at sum
  rw [g.labels]
  exact (Nat.add_le_add_left (card_le_card g.sub) _).trans sum

end ModularGame.Virtual
