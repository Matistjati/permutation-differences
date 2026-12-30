import ModularGame.Reserve.Actual
import ModularGame.Long.Robust

/-!
# Drawing an actual generator block or an actual family of lists

The laws used at a given state can depend on that state and on every
previous acceptance. The spectral hypothesis at that state follows
from a single event concerning the original sample.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Long Samples

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {T w Λ L M F j b : ℕ} {S : Finset G} {x y : I → G} {U X V A : Finset I}
  {k : Kit I} {s : Phase (I ⊕ I) G} {Y : Finset Idx}

theorem onHand
    (ready : Open (k.depot U X) (Sum.elim x y) F L w Λ s j)
    (stock : Stocked (k.depot U X) (Sum.elim x y) F L w Λ)
    (h : Size (Fintype.card G) T w Λ L M F)
    (good : Robust x X k.pop.card) :
    GoodPool (Sum.elim x y) s.X k.pop.card :=
  good.inl y s.X ready.first (ready.large stock h).1

theorem Stage.gens {D : Finset G} (h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card)
    (blk : GenBlock x (8*budget G F) M (blockSize F L w) w A D) (y : I → G) :
    Generators (Sum.elim x y) (left A) D s.Q.holes.card (budget G F) w L := by
  refine ⟨blk.live,h.entry.trans blk.large,?_,?_⟩
  · have := blk.seed
    omega
  · intro g hg
    rw [left_freq]
    exact h.copies.trans (blk.copies g hg)

variable [Nonempty I]

theorem use_generators
    (ready : Open (k.depot U X) (Sum.elim x y) F L w Λ s j)
    (stock : Stocked (k.depot U X) (Sum.elim x y) F L w Λ)
    (h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card)
    (offer : Offered (k.depot U X) F L w Λ s Y)
    (draw : budget G F ≤ k.pop.card) (count : k.last.card = poolSize F L w)
    (serial : k.kind = .serial)
    (bank : GeneratorBank x U (Pattern.row L Λ) (8*budget G F) M (blockSize F L w) w
      k.store k.blocks) :
    CanTry (k.depot U X) (Sum.elim x y) F L w Λ s Y (Robust x X k.pop.card) := by
  obtain ⟨sel,pick⟩ := offer
  have one : Y.card = 1 := by
    change Pattern.draw _ _ k.kind at pick
    rw [serial] at pick
    exact pick
  obtain ⟨i,eq⟩ := card_eq_one.mp one
  have chosen : i ∈ Pattern.row L Λ := by
    have mem := (mem_sdiff.mp (sel (show i ∈ Y by rw [eq]; exact mem_singleton_self _))).1
    change i ∈ Pattern.ids F L w Λ k.kind at mem
    rw [serial] at mem
    exact mem
  obtain ⟨D,blk⟩ := (bank.part i chosen).2.2
  exact ready.flow stock h ⟨sel,pick⟩
    (fun g => (onHand ready stock h.toSize g).lower draw) ((left_card _).trans count)
    i eq D blk.short (h.gens (s:=s) blk y)

omit [Nonempty I] in
theorem list_parts {H : Type*} [AddCommGroup H] {v : H} {φ : G →+ H}
    {r : ℕ} (stock : Stocked (k.depot U X) (Sum.elim x y) F L w Λ)
    (offer : Offered (k.depot U X) F L w Λ s Y)
    (usable : ∀ i ∈ Y, ∃ l, ListOK (fun z => φ (x z)-v) (k.blocks i) r l) :
    let a := k.depot U X
    ∃ g : ↥Y → ℕ → (I ⊕ I),
      ListWalk.Lists (middle a.blocks Y) (chosen a Y) g r ∧
      ∀ i, Function.Injective (fun t : Fin (r+1) =>
        ListWalk.offset φ v ((Sum.elim x y) ∘ g i) t.val) := by
  dsimp only
  choose l ok using (fun i : ↥Y => usable i.val i.property)
  refine ⟨fun i j => Sum.inl (l i j),⟨?_,?_,?_,?_⟩,?_⟩
  · intro i z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem Sum.inl ((ok i).mem t (mem_range.mp ht))
  · exact fun i z hz => mem_biUnion.mpr ⟨i.val,i.property,hz⟩
  · intro i t ht u hu eq
    exact (ok i).noReuse t (mem_range.mp ht) u (mem_range.mp hu) (Sum.inl.inj eq)
  · intro i j ne
    exact stock.different i.val (mem_sdiff.mp (offer.1 i.property)).1
      j.val (mem_sdiff.mp (offer.1 j.property)).1 (fun e => ne (Subtype.ext e))
  · exact fun i => (ok i).offsets le_rfl

omit [Nonempty I] in
theorem qualify_lists {a : G} {K : AddSubgroup G}
    (h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card)
    (offer : Offered (k.depot U X) F L w Λ s Y) (dyad : k.kind = .dyadic)
    (bank : ListBank (residue K a x) U (table F L w) (listLength F L) k.store k.blocks) :
    Y.card = s.Q.holes.card ∧
    ∀ i ∈ Y, ∃ l, ListOK (residue K a x) (k.blocks i) (ListWalk.Span s.Q (budget G F) L) l := by
  have pick : Pattern.draw s.Q.holes.card Y k.kind := offer.2
  rw [dyad,Pattern.draw] at pick
  refine ⟨pick.2,?_⟩
  intro i hi
  have take : i ∈ Pattern.ids F L w Λ k.kind := (mem_sdiff.mp (offer.1 hi)).1
  rw [dyad] at take
  obtain ⟨l,ok⟩ := (bank.part i take).2.2
  exact ⟨l,ok.shorten (h.enough h.more (pick.1 hi))⟩

theorem use_lists
    (ready : Open (k.depot U X) (Sum.elim x y) F L w Λ s j)
    (stock : Stocked (k.depot U X) (Sum.elim x y) F L w Λ)
    (h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card)
    (offer : Offered (k.depot U X) F L w Λ s Y)
    (draw : budget G F ≤ k.pop.card) (count : k.last.card = poolSize F L w)
    (dyad : k.kind = .dyadic)
    (sample : X ⊆ k.pop) (swap : Substitution x y (k.mark X) S b)
    {a : G} {K : AddSubgroup G} (sub : V ⊆ U)
    (loss : U.card ≤ V.card + 2*(M*blockSize F L w)) (first : k.pop ⊆ V)
    (inside : ∀ i ∈ V, x i-a ∈ K) (targets : ∀ g ∈ S, g-a ∈ K)
    (bank : ListBank (residue K a x) U (table F L w) (listLength F L) k.store k.blocks) :
    CanTry (k.depot U X) (Sum.elim x y) F L w Λ s Y (Robust x X k.pop.card) := by
  let ψ := QuotientAddGroup.mk' K
  let e := 2*(M*blockSize F L w)
  obtain ⟨len,usable⟩ := qualify_lists h offer dyad bank
  obtain ⟨g,lists,offset⟩ := list_parts (φ:=ψ) (v:=ψ a)
    (r:=ListWalk.Span s.Q (budget G F) L) stock offer usable
  have data : QuotientData s.Q (Sum.elim x y) s.X g
      (ListWalk.Span s.Q (budget G F) L) e ψ (ψ a) := by
    refine ⟨?_,offset,?_⟩
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (ready.first hz)
      exact quotient_eq (inside i (first (sample hi)))
    · intro N ok eq σ ext
      exact swap.exceptions ok ext (eq ▸ ready.inside) loss sub inside targets
  have cap : ListRange s.Q.holes.card (Fintype.card G) (budget G F)
      (Fintype.card ↥Y) e w L := by
    rw [Fintype.card_coe,len]
    exact h.error le_rfl
  have sup := ready.supply stock offer
  have sizes := ready.sizes stock h ((left_card _).trans count)
  exact ⟨_,_,.lists K a g e sup sizes lists data cap,fun good =>
    Operational.lists_probability sup sizes lists data cap ((onHand ready stock h.toSize good).lower draw)⟩

theorem Packed.deploy [Fintype I] (p : Packed x U S (Fintype.card G) M F L w Λ k)
    (size : Size (Fintype.card G) T w Λ L M F)
    (sample : X ⊆ k.pop) (len : X.card = poolSize F L w) (swap : Substitution x y (k.mark X) S b) :
    let a := k.depot U X
    let z := Sum.elim x y
    Supplied a z F L w Λ (Robust x X k.pop.card) (Performed a z F L w Λ) := by
  dsimp only
  apply trials
  intro s j ready more Y offer
  have h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card := ⟨size,more,ready.ceiling⟩
  have stock := p.stocked sample len y
  cases p.choice with
  | short draw =>
    exact ready.short stock h Y fun good => (onHand ready stock size good).lower draw
  | flow draw count serial bank =>
    exact use_generators ready stock h offer draw count serial bank
  | lists draw count dyad a K V sub loss first inside targets bank =>
    exact use_lists ready stock h offer draw count dyad sample swap sub loss first inside targets bank

end ModularGame.Reserve
