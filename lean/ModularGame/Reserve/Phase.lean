import ModularGame.WalkScale
import ModularGame.Reserve.Bill
import ModularGame.Reserve.Run

/-!
# State of the long-walk phase

The run accesses any given occurrence at most once as a new label.
The invariant distinguishes consumed occurrences from occurrences on
the matching, which may have changed again in later steps.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Long Matching Samples

structure Depot (I : Type*) where
  domain : Finset I
  X : Finset I
  Z : Finset I
  kind : Pattern
  blocks : Idx → Finset I

structure Phase (I G : Type*) where
  Q : Matching I G
  X : Finset I
  Z : Finset I
  spent : Finset Idx

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {n T w Λ L M F k : ℕ} {a : Depot I} {x : I → G} {s : Phase I G}
  {Y : Finset Idx} {b : Idx} {Q N : Matching I G}

def Depot.all (a : Depot I) (F L w Λ : ℕ) := Pattern.ids F L w Λ a.kind

structure Stocked (a : Depot I) (x : I → G) (F L w Λ : ℕ) : Prop where
  first : a.X ⊆ a.domain
  last : a.Z ⊆ a.domain
  inside : ∀ i ∈ a.all F L w Λ, a.blocks i ⊆ a.domain
  apart : Disjoint a.X a.Z
  separate : ∀ i ∈ a.all F L w Λ, Disjoint (a.X ∪ a.Z) (a.blocks i)
  different : ∀ i ∈ a.all F L w Λ, ∀ j ∈ a.all F L w Λ, i ≠ j →
    Disjoint (a.blocks i) (a.blocks j)
  inj : Set.InjOn x ↑(a.X ∪ a.Z)
  size : a.X.card = poolSize F L w

def initial (a : Depot I) (Q : Matching I G) : Phase I G := ⟨Q,a.X,a.Z,∅⟩

def toll (w r m : ℕ) := 2*(r-m)*(Scale.time w+1)

structure Open (a : Depot I) (x : I → G) (F L w Λ : ℕ) (s : Phase I G) (k : ℕ) : Prop where
  ok : s.Q.Valid x
  inside : s.Q.used ⊆ a.domain
  floor : L ≤ s.Q.holes.card
  ceiling : s.Q.holes.card ≤ startHoles F L
  first : s.X ⊆ a.X
  last : s.Z ⊆ a.Z
  free : Disjoint s.Q.used (s.X ∪ s.Z)
  fresh : ∀ i ∈ a.all F L w Λ \ s.spent, Disjoint s.Q.used (a.blocks i)
  left : a.X.card ≤ s.X.card + toll w (startHoles F L) s.Q.holes.card
  right : a.Z.card ≤ s.Z.card + 2*(startHoles F L - s.Q.holes.card)
  funds : Pattern.funded L Λ k s.Q.holes.card s.spent a.kind

def Offered (a : Depot I) (F L w Λ : ℕ) (s : Phase I G) (Y : Finset Idx) :=
  Y ⊆ a.all F L w Λ \ s.spent ∧ Pattern.draw s.Q.holes.card Y a.kind

theorem initial_open (ok : Q.Valid x) (inside : Q.used ⊆ a.domain)
    (floor : Q.holes.card = startHoles F L)
    (free : Disjoint Q.used (a.X ∪ a.Z))
    (fresh : ∀ i ∈ a.all F L w Λ, Disjoint Q.used (a.blocks i)) :
    Open a x F L w Λ (initial a Q) (blockCount L Λ) := by
  refine ⟨ok,inside,?_,floor.le,Subset.refl _,Subset.refl _,free,
    fun i hi => fresh i (mem_sdiff.mp hi).1,Nat.le_add_right _ _,
    Nat.le_add_right _ _,Pattern.start _ _ _ _⟩
  change L ≤ Q.holes.card
  rw [floor]
  exact (by omega : L ≤ 2*L).trans (le_max_left _ _)

theorem Open.back (h : Open a x F L w Λ s (k+1)) : Open a x F L w Λ s k :=
  {h with funds := Pattern.back h.funds}

theorem Open.supply (h : Open a x F L w Λ s k) (stk : Stocked a x F L w Λ)
    (offer : Offered a F L w Λ s Y) :
    Supply s.Q x s.X (middle a.blocks Y) s.Z := by
  have far : Disjoint (s.X ∪ s.Z) (middle a.blocks Y) := by
    refine disjoint_left.mpr ?_
    intro u hu hit
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hit
    exact disjoint_left.mp (stk.separate i (mem_sdiff.mp (offer.1 hi)).1)
      ((union_subset_union h.first h.last) hu) mem
  have fresh : Disjoint s.Q.used (middle a.blocks Y) := by
    apply disjoint_left.mpr
    intro u hu hit
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hit
    exact disjoint_left.mp (h.fresh i (offer.1 hi)) hu mem
  refine ⟨h.ok,stk.inj.mono ?_,(disjoint_union_left.mp far).1,
    disjoint_union_left.mpr ⟨stk.apart.mono h.first h.last,(disjoint_union_left.mp far).2.symm⟩,?_⟩
  · exact h.first.trans subset_union_left
  · rw [union_right_comm]
    exact disjoint_union_right.mpr ⟨h.free,fresh⟩

def after (s : Phase I G) (N : Matching I G) (A C : Finset I) (D : Finset Idx) :
    Phase I G := ⟨N,s.X \ A,s.Z \ C,s.spent ∪ D⟩

theorem Open.update {A C : Finset I} {D : Finset Idx}
    (h : Open a x F L w Λ s (k+1)) (stk : Stocked a x F L w Λ)
    (offer : Offered a F L w Λ s Y) (mp : 1 < s.Q.holes.card)
    (ok : N.Valid x) (le : L ≤ N.holes.card) (lt : N.holes.card < s.Q.holes.card)
    (info : Withdraw s.X s.Z a.blocks Y (Scale.time w)
      (s.Q.holes.card-N.holes.card) A C D)
    (sub : N.used ⊆ s.Q.used ∪ (A ∪ C ∪ middle a.blocks D)) :
    Open a x F L w Λ (after s N A C D) k := by
  have blocks := info.blocks.trans offer.1
  have full : A ∪ C ⊆ a.X ∪ a.Z :=
    union_subset_union (info.first.trans h.first) (info.last.trans h.last)
  have spent (i : Idx) (hi : i ∈ D) := (mem_sdiff.mp (blocks hi)).1
  have remain : s.X \ A ∪ (s.Z \ C) ⊆ s.X ∪ s.Z :=
    union_subset_union sdiff_subset sdiff_subset
  have res : s.X \ A ∪ (s.Z \ C) ⊆ a.X ∪ a.Z :=
    remain.trans (union_subset_union h.first h.last)
  refine ⟨ok,?_,le,lt.le.trans h.ceiling,sdiff_subset.trans h.first,sdiff_subset.trans h.last,
    ?_,?_,?_,?_,Pattern.advance h.funds offer.2 info.blocks mp lt info.blocksPaid⟩
  · exact sub.trans (union_subset h.inside (union_subset
      (full.trans (union_subset stk.first stk.last))
      (biUnion_subset.mpr fun i hi => stk.inside i (spent i hi))))
  · apply disjoint_left.mpr
    intro u hu rem
    change u ∈ (s.X \ A) ∪ (s.Z \ C) at rem
    rcases mem_union.mp (sub hu) with old|new
    · exact disjoint_left.mp h.free old (remain rem)
    rcases mem_union.mp new with fresh|hit
    · rcases mem_union.mp fresh with ha|hc <;> rcases mem_union.mp rem with hx|hz
      · exact (mem_sdiff.mp hx).2 ha
      · exact disjoint_left.mp stk.apart (h.first (info.first ha)) (h.last (mem_sdiff.mp hz).1)
      · exact disjoint_left.mp stk.apart (h.first (mem_sdiff.mp hx).1) (h.last (info.last hc))
      · exact (mem_sdiff.mp hz).2 hc
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hit
    exact disjoint_left.mp (stk.separate i (spent _ hi)) (res rem) hu
  · intro j hj
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hj
    have old : j ∉ s.spent := fun hj => miss (mem_union_left _ hj)
    have untouched : j ∉ D := fun hj => miss (mem_union_right _ hj)
    apply disjoint_left.mpr
    intro u hu hB
    rcases mem_union.mp (sub hu) with oldUsed|new
    · exact disjoint_left.mp (h.fresh j (mem_sdiff.mpr ⟨mem,old⟩)) oldUsed hB
    rcases mem_union.mp new with inAC|hit
    · exact disjoint_left.mp (stk.separate _ mem) (full inAC) hB
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hit
    have ne : i ≠ j := by rintro rfl; contradiction
    exact disjoint_left.mp (stk.different _ (spent _ hi) _ mem ne) hu hB
  · have total := card_sdiff_add_card_eq_card info.first
    have old := h.left
    have bound := info.firstPaid
    have hi := h.ceiling
    have eq : startHoles F L - N.holes.card =
        (startHoles F L - s.Q.holes.card) + (s.Q.holes.card-N.holes.card) := by omega
    dsimp only [after,toll]
    unfold toll at old
    rw [eq,mul_add 2,add_mul]
    omega
  · have total := card_sdiff_add_card_eq_card info.last
    have old := h.right
    have bound := info.lastPaid
    have hi := h.ceiling
    dsimp only [after]
    omega

end ModularGame.Reserve
