import ModularGame.Template.Opening

/-!
# Disjoint proposals can be combined

A proposal names the old slots to be changed and a source request
for each. Its footprint contains both old and requested sources.
Disjoint footprints permit union without modifying the requests.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G J I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M N : State G} {h : G} {B U V : Finset G}
  {g f f' : G → ℕ} {u v r : ℕ}

def Proposal (M : State G) (B : Finset G) (h : G) (U : Finset G)
    (f : G → ℕ) (u : ℕ) :=
  ∃ (T : Finset G) (p : G → G), Requests M T h p ∧ T ⊆ U ∧ T.image p ⊆ U ∧
    (∀ d, freq T (labels M p) d ≤ f d) ∧ u ≤ (T ∩ B).card

omit [Fintype G] [AddCommGroup G] in
theorem agree {a b : J → G} {S : Finset J} (same : ∀ j ∈ S, a j = b j) (d : G) :
    freq S a d = freq S b d :=
  congrArg Finset.card (filter_congr fun j hj => by rw [same _ hj])

theorem Proposal.zero (M : State G) (B : Finset G) (h : G) :
    Proposal M B h ∅ (fun _ => 0) 0 :=
  ⟨∅,id,⟨empty_subset _,fun _ _ => rfl,Set.injOn_id _,by simp⟩,
    empty_subset _,by simp,by simp [freq],Nat.zero_le _⟩

theorem Proposal.add (one : Proposal M B h U f u) (two : Proposal M B h V f' v)
    (dis : Disjoint U V) : Proposal M B h (U ∪ V) (fun d => f d + f' d) (u+v) := by
  obtain ⟨S,p,a,sub,tails,cost,hits⟩ := one
  obtain ⟨T,q,b,sub',tails',cost',hits'⟩ := two
  have far := dis.mono sub sub'
  let t (i : G) := if i ∈ S then p i else q i
  have left (i : G) (hi : i ∈ S) : t i = p i := ite_eq_left hi
  have right (i : G) (hi : i ∈ T) : t i = q i := ite_eq_right (disjoint_right.mp far hi)
  have pl (i : G) (hi : i ∈ S) : t i ∈ U := by
    rw [left _ hi]
    exact tails (mem_image_of_mem _ hi)
  have qr (i : G) (hi : i ∈ T) : t i ∈ V := by
    rw [right _ hi]
    exact tails' (mem_image_of_mem _ hi)
  refine ⟨S ∪ T,t,⟨union_subset a.inside b.inside,?_,?_,?_⟩,union_subset_union sub sub',?_,?_,?_⟩
  · intro i hi
    obtain ⟨old,out⟩ := mem_sdiff.mp hi
    have away := not_or.mp (mt mem_union.mpr out)
    rw [show t i = q i from ite_eq_right away.1]
    exact b.fixed _ (mem_sdiff.mpr ⟨old,away.2⟩)
  · intro i hi j hj eq
    rcases mem_union.mp hi with l|l <;> rcases mem_union.mp hj with k|k
    · rw [left _ l,left _ k] at eq
      exact a.inj l k eq
    · exact (disjoint_left.mp dis (pl i l) (eq.symm ▸ qr j k)).elim
    · exact (disjoint_left.mp dis (pl j k) (eq ▸ qr i l)).elim
    rw [right _ l,right _ k] at eq
    exact b.inj l k eq
  · intro i hi old
    rcases mem_union.mp hi with l|l
    · rw [left _ l] at old ⊢
      exact (a.safe i l old).imp_left (fun h => mem_union_left _ h)
    rw [right _ l] at old ⊢
    exact (b.safe i l old).imp_left (fun h => mem_union_right _ h)
  · apply image_subset_iff.mpr
    intro i hi
    rcases mem_union.mp hi with l|l
    · exact mem_union_left _ (pl i l)
    exact mem_union_right _ (qr i l)
  · intro d
    have first : ∀ i ∈ S, labels M t i = labels M p i :=
      fun i hi => by rw [labels,labels,left _ hi]
    have second : ∀ i ∈ T, labels M t i = labels M q i :=
      fun i hi => by rw [labels,labels,right _ hi]
    rw [degree_union far,agree first d,agree second d]
    exact Nat.add_le_add (cost _) (cost' _)
  rw [union_inter_distrib_right,card_union_of_disjoint
    (far.mono inter_subset_left inter_subset_left)]
  exact Nat.add_le_add hits hits'

theorem Proposal.combine {S : Finset J} {W : J → Finset G} {cost : J → G → ℕ}
    (each : ∀ j ∈ S, Proposal M B h (W j) (cost j) u)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j)) :
    Proposal M B h (S.biUnion W) (fun d => ∑ j ∈ S, cost j d) (S.card*u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Proposal.zero M B h
  | @insert j S out ih =>
    have below := subset_insert j S
    have tail := ih (fun i hi => each i (below hi))
      (fun a ha b hb => dis a (below ha) b (below hb))
    have no : Disjoint (W j) (S.biUnion W) := by
      apply disjoint_left.mpr
      intro v hj hv
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hv
      exact disjoint_left.mp (dis j (mem_insert_self _ _) i (below hi)
        (fun eq => out (eq.symm ▸ hi))) hj hit
    simp only [biUnion_insert,card_insert_of_notMem out,add_mul,one_mul,sum_insert out]
    rw [add_comm _ u]
    exact (each j (mem_insert_self _ _)).add tail no

structure Batch (M N : State G) (g : G → ℕ) (r u : ℕ) (h : G) (c : ℕ) : Prop where
  trace : ∃ T p, Installed M N T h p c ∧ Fall M N g T ∧ u ≤ (T ∩ M.active g r).card
  progress : Improves M N g r u
  cost : c ≤ M.S.card
  size : N.S.card = M.S.card

theorem Proposal.execute (one : Proposal M B h U f u)
    (within : ∀ d, f d ≤ g d - M.count d) (marked : B ⊆ M.active g r) :
    ∃ N c, Batch M N g r u h c := by
  obtain ⟨T,p,requests,_,_,need,visits⟩ := one
  obtain ⟨N,c,run⟩ := install requests
  have drop : Fall M N g T := by
    intro d
    rw [run.count]
    exact Nat.add_le_add_left ((need d).trans (within d)) _
  have amount := visits.trans (card_le_card (inter_subset_inter (Subset.refl T) marked))
  exact ⟨N,c,⟨T,p,run,drop,amount⟩,
    drop.improves requests.inside amount run.size.le (fun h => (h.ne run.size).elim),
    run.cost,run.size⟩

end ModularGame.Template
