import ModularGame.Long.Tags
import ModularGame.Long.Spin

/-!
# Recording consumption and gain after the two reflections

Each selected walk comes with a set of reserved occurrences
that pays for every label it consumes. The sets may be larger
than the labels left after loop deletion.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Virtual Matching Samples

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {M N : Matching I G} {x : I → G} {X : Finset I} {S T : Finset G}
  {h k : G} {fee ℓ D : ℕ} {p : G → Offer I G} {pay : Finset I → Prop}

structure Progress (M : Matching I G) (x : I → G) (ℓ D : ℕ) (pay : Finset I → Prop)
    (N : Matching I G) : Prop where
  valid : N.Valid x
  less : N.holes.card < M.holes.card
  cap : M.holes.card - N.holes.card ≤ ℓ
  gain : M.holes.card ≤ D*(M.holes.card - N.holes.card)
  run : ∃ h k X p S T fee, Gain M N x h k X p S T fee ∧
    S.card ≤ 2*(M.holes.card - N.holes.card) ∧ S.card ≤ ℓ ∧
    ∃ bill : ↥S → Finset I, (∀ w, pay (bill w) ∧ (p w.val).labels ⊆ bill w) ∧
      N.used ⊆ M.used ∪ (univ.biUnion bill)

theorem Progress.paid (a : Progress M x ℓ D pay N) :
    ∃ S : Finset G, S.card ≤ 2*(M.holes.card - N.holes.card) ∧ S.card ≤ ℓ ∧
      ∃ bill : ↥S → Finset I, (∀ w, pay (bill w)) ∧
        N.used ⊆ M.used ∪ (univ.biUnion bill) := by
  obtain ⟨_,_,_,_,S,_,_,_,hi,lo,bill,rule,sub⟩ := a.run
  exact ⟨S,hi,lo,bill,fun i => (rule i).1,sub⟩

theorem progress (ok : M.Valid x) (mp : 0 < M.holes.card)
    (g : Gain M N x h k X p S T fee) (size : S.card ≤ ℓ)
    (bound : M.holes.card ≤ D*S.card)
    (covered : ∀ w ∈ S, ∃ Y, pay Y ∧ (p w).labels ⊆ Y) :
    Progress M x ℓ (2*D) pay N := by
  have eq : N.holes.card + T.card = M.holes.card := by
    have le := g.valid.card_used_le
    rw [g.valid.card_holes,ok.card_holes,g.count]
    rw [g.count] at le
    omega
  have diff : M.holes.card-N.holes.card = T.card := by omega
  have small := card_le_card g.sub
  have mass := g.size
  have tp := Nat.pos_of_mul_pos_left (mp.trans_le bound)
  refine ⟨g.valid,by omega,by omega,?_,h,k,X,p,S,T,fee,g,by omega,size,?_⟩
  · rw [diff]
    linarith only [bound,Nat.mul_le_mul_left D mass]
  have line (w : ↥S) : ∃ Y, pay Y ∧ (p w.val).labels ⊆ Y := covered w.val w.property
  choose bill ruled using line
  have label {w : G} (hw : w ∈ S) : (p w).labels ⊆ univ.biUnion bill :=
    fun _ hi => mem_biUnion.mpr ⟨⟨w,hw⟩,mem_univ _,(ruled ⟨w,hw⟩).2 hi⟩
  refine ⟨bill,ruled,?_⟩
  rw [g.slots]
  apply union_subset_union sdiff_subset
  intro i hi
  rcases mem_union.mp hi with step | last
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp step
    obtain ⟨w,hw,hit⟩ := mem_usedSlots.mp hj
    rw [g.chosen.owner hw hit]
    exact label hw ((p w).take_mem hit)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp last
  exact label (g.sub hw) (p w).final_mem

variable {J V : Type*} [Fintype J] [DecidableEq J] [DecidableEq V]
  {P : Series I G J V ℓ} {σ : Equiv.Perm G} {Y : Finset I} {Z : Finset G}
  {z : Append.Draw J Z} {f : ↥Z → I} {r : G → J} {B c p' L : ℕ} {E : Finset G}

namespace Series

structure Realizable (P : Series I G J V ℓ) (M : Matching I G) (x : I → G)
    (σ : Equiv.Perm G) (h : G) (X Y : Finset I) (f : ↥Z → I) (pay : Finset I → Prop) :
    Prop where
  ok : M.Valid x
  sound : P.Sound M x σ h X
  last : Last x X Y f
  dis : Disjoint M.used (X ∪ Y)
  clear : ∀ j, Disjoint (P.seen j) (forbidden M x σ h)
  pays : ∀ i c v, pay (insert (f v) (P.need i c))

/-- Provenance of a compatible subfamily from the sampled series and final draw. -/
def Selected (P : Series I G J V ℓ) (M : Matching I G) (x : I → G) (σ : Equiv.Perm G)
    (h k : G) (f : ↥Z → I) (z : Append.Draw J Z) (r : G → J) (S : Finset G)
    (p : G → Offer I G) : Prop :=
  Compatible M.holes (Append.endpoint P.base z) r (P.allTags z) P.seen
    (P.marking M x σ h) k S ∧ P.Sourced M σ f z r S p

def Executed (M N : Matching I G) (x : I → G) (h k : G) (X : Finset I)
    (ℓ D : ℕ) (pay : Finset I → Prop) (A : Finset G)
    (origin : Finset G → (G → Offer I G) → Prop) :=
  ∃ S ⊆ A, S.card ≤ ℓ ∧ M.holes.card ≤ D*S.card ∧
    ∃ p T fee, Gain M N x h k X p S T fee ∧ origin S p ∧
      ∀ w ∈ S, ∃ Y, pay Y ∧ (p w).labels ⊆ Y

theorem Executed.progress {A : Finset G} {origin : Finset G → (G → Offer I G) → Prop}
    (run : Executed M N x h k X ℓ D pay A origin)
    (ok : M.Valid x) (mp : 0 < M.holes.card) : Progress M x ℓ (2*D) pay N := by
  obtain ⟨_,_,size,bound,_,_,_,g,_,covered⟩ := run
  exact Long.progress ok mp g size bound covered

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem Realizable.cap [Nonempty I] (a : P.Realizable M x σ h X Y f pay)
    (ready : Compatible M.holes (Append.endpoint P.base z) r (P.allTags z) P.seen
      (P.marking M x σ h) k S)
    (limit : M.holes.card ≤ L*ℓ) (gain : M.holes.card ≤ factor B c p'*L*S.card) :
    ∃ N, Executed M N x h k (X ∪ Y) ℓ (factor B c p'*L) pay S
      (P.Selected M x σ h k f z r) := by
  obtain ⟨T,sub,sz,enough⟩ := limit_size S limit gain
  obtain ⟨q,chosen,source⟩ :=
    a.sound.assigned a.last a.dis a.clear (ready.subset sub) sz
  obtain ⟨W,N,fee,g⟩ := chosen.realize a.ok
  refine ⟨N,T,sub,sz,enough,q,W,fee,g,⟨ready.subset sub,source⟩,?_⟩
  obtain ⟨color,assigned⟩ := source
  intro w hw
  exact ⟨_,a.pays (r w) (color ⟨w,hw⟩) (z (r w)),(assigned ⟨w,hw⟩).1⟩

end Series
end ModularGame.Long
