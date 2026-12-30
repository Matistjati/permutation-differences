module

public import ModularGame.Inverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting ordered witnesses

A history lists the ordered hole pairs in reverse chronological order.
The insertion order is fixed throughout. At a stage with m holes,
every history has m(m-1) extensions. For each fixed outcome, recording
the other hole at each backward step suffices to recover the history.
-/
open Finset
noncomputable section
namespace ModularGame
namespace Counting
open Matching
variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]
  {x f : I → G} {L : List I} {P : List (G × G)} {p : G × G} {i : I}

def run (x : I → G) : List I → List (G × G) → Matching I G
  | i :: L, p :: P => (run x L P).extend x (x i + p.1 + p.2) p.1 p.2 i
  | _, _ => empty I G

def children (x : I → G) (L : List I) (P : List (G × G)) :=
  (run x L P).holes.offDiag.image (fun p => p :: P)

def histories (x : I → G) : List I → Finset (List (G × G))
  | [] => {[]}
  | _ :: L => (histories x L).biUnion (children x L)

theorem mem_history :
    p :: P ∈ histories x (i::L) ↔ P ∈ histories x L ∧ p ∈ (run x L P).holes.offDiag := by
  cases p
  simp [histories,children]

theorem history_cons (h : P ∈ histories x (i::L)) :
    ∃ (q : G × G) (Q : List (G × G)), P = q :: Q ∧ Q ∈ histories x L ∧
      q ∈ (run x L Q).holes.offDiag := by
  rw [histories] at h
  obtain ⟨Q,hQ,child⟩ := mem_biUnion.mp h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp child
  exact ⟨q,Q,rfl,hQ,hq⟩

theorem reach (nodup : L.Nodup) (h : P ∈ histories x L) :
    (run x L P).Valid x ∧ (run x L P).used = L.toFinset := by
  induction L generalizing P with
  | nil =>
    have : P = [] := by simpa [histories] using h
    subst P
    exact ⟨empty_valid x,by simp [run,empty]⟩
  | cons i L ih =>
    obtain ⟨q,Q,rfl,old,hq⟩ := history_cons h
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    obtain ⟨ok,used⟩ := ih nd old
    have hi : i ∉ (run x L Q).used := by simpa [used] using fresh
    obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp hq
    rw [run]
    exact ⟨extend_valid ok (mem_holes.mp hs) (mem_holes.mp ht) ne hi rfl,
      by rw [extend_used,used,List.toFinset_cons]⟩

theorem children_count (nodup : L.Nodup) (h : P ∈ histories x L) :
    let m := Fintype.card G - L.length
    (children x L P).card = m * (m-1) := by
  intro m
  have inj : Function.Injective (fun p : G × G => p :: P) :=
    fun _ _ e => (List.cons.inj e).1
  obtain ⟨ok,used⟩ := reach nodup h
  rw [children,card_image_of_injective _ inj,offDiag_card,ok.card_holes,used,
    List.toFinset_card_of_nodup nodup,Nat.mul_sub m m 1,mul_one]

theorem step_count (x : I → G) (i : I) (nodup : L.Nodup) :
    let m := Fintype.card G - L.length
    (histories x (i::L)).card = (histories x L).card * (m * (m-1)) := by
  intro m
  have dis : (↑(histories x L) : Set (List (G × G))).PairwiseDisjoint (children x L) := by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht
    obtain ⟨q,_,e⟩ := mem_image.mp ht'
    exact ne (List.cons.inj e.symm).2
  rw [histories,card_biUnion dis,
    sum_congr rfl (fun P hP => children_count nodup hP),sum_const,smul_eq_mul]

theorem histories_count (x : I → G) (nodup : L.Nodup)
    (small : L.length < Fintype.card G) :
    let n := Fintype.card G
    let m := n - L.length
    (histories x L).card * (m.factorial * (m-1).factorial) =
      n.factorial * (n-1).factorial := by
  induction L with
  | nil => simp [histories]
  | cons i L ih =>
    have nd := (List.nodup_cons.mp nodup).2
    rw [List.length_cons] at small
    have prev := ih nd (by omega)
    dsimp only [List.length_cons] at prev ⊢
    rw [step_count x i nd]
    let m := Fintype.card G - L.length
    have two : 2 ≤ m := by unfold m; omega
    have fac (a : ℕ) (ha : 0 < a) : a.factorial = a * (a-1).factorial := by
      exact (congrArg Nat.factorial (Nat.sub_add_cancel ha).symm).trans
        ((Nat.factorial_succ (a-1)).trans (by rw [Nat.sub_add_cancel ha]))
    rw [show Fintype.card G - (L.length+1) = m-1 by unfold m; omega]
    apply Eq.trans _ prev
    change (histories x L).card * (m*(m-1)) * ((m-1).factorial * (m-1-1).factorial) =
      (histories x L).card * (m.factorial * (m-1).factorial)
    rw [fac m (by omega),fac (m-1) (by omega)]
    ring

open scoped Classical
def fiber (x : I → G) (L : List I) (f : I → G) :=
  (histories x L).filter (fun P => (run x L P).Agrees f)

theorem mem_fiber : P ∈ fiber x L f ↔ P ∈ histories x L ∧ (run x L P).Agrees f :=
  mem_filter

def before (x : I → G) (i : I) (L : List I) (f : I → G) (s : G) :=
  reconstruct L.toFinset x f (x i + s + f i) s

/-- All histories ending with the prescribed sources lie in a union
of at most n-1 families of predecessor histories. -/
theorem inverse_cover (nodup : (i::L).Nodup) (x f : I → G) :
    fiber x (i::L) f ⊆ (univ.erase (f i)).biUnion fun s =>
      (fiber x L (before x i L f s)).image (fun P => (s,f i) :: P) := by
  intro P hp
  obtain ⟨hist,out⟩ := mem_fiber.mp hp
  obtain ⟨⟨s,t⟩,Q,rfl,old,hq⟩ := history_cons hist
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
  obtain ⟨ok,used⟩ := reach nd old
  have hi : i ∉ (run x L Q).used := by simpa [used] using fresh
  obtain ⟨hs,_,ne⟩ := mem_offDiag.mp hq
  rw [run] at out
  obtain ⟨ht,original⟩ := insertion_inverse ok (mem_holes.mp hs) hi out
  change t = f i at ht
  subst t
  refine mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,mem_univ _⟩,mem_image.mpr ⟨Q,?_,rfl⟩⟩
  rw [used] at original
  exact mem_fiber.mpr ⟨old,original⟩

theorem fiber_bound (nodup : L.Nodup) (x f : I → G) :
    (fiber x L f).card ≤ (Fintype.card G - 1)^L.length := by
  induction L generalizing f with
  | nil =>
    apply le_trans (card_le_card (show fiber x [] f ⊆ histories x [] from filter_subset _ _))
    simp [histories]
  | cons i L ih =>
    apply (card_le_card (inverse_cover nodup x f)).trans
    apply card_biUnion_le.trans
    have nd := (List.nodup_cons.mp nodup).2
    let a := (Fintype.card G - 1)^L.length
    apply le_trans (b:=∑ _ ∈ univ.erase (f i), a)
    · exact sum_le_sum fun s _ => card_image_le.trans (ih nd _)
    · rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
        List.length_cons,pow_succ']

theorem terminal_count (x : I → G) (nodup : L.Nodup)
    (len : L.length = Fintype.card G-1) :
    (histories x L).card = (Fintype.card G).factorial * (Fintype.card G-1).factorial := by
  have pos := Fintype.card_pos (α:=G)
  have size := histories_count x nodup (by omega)
  dsimp only at size
  rw [show Fintype.card G - L.length = 1 by omega] at size
  simpa using size

variable [Fintype I]

/-- Every legal history leads to an ordered witness. -/
theorem output (card : Fintype.card I = Fintype.card G)
    (nodup : L.Nodup) (len : L.length = Fintype.card G-1)
    (zero : ∑ j, x j = 0) (hist : P ∈ histories x L) :
    ∃ p : {p : (I ≃ G) × (I ≃ G) // ∀ j, x j = p.1 j + p.2 j},
      P ∈ fiber x L (fun j => -p.val.2 j) := by
  obtain ⟨ok,used⟩ := reach nodup hist
  have last : (run x L P).pending.card = 1 := by
    rw [ok.pending_holes card,ok.card_holes,used,List.toFinset_card_of_nodup nodup,len]
    have := Fintype.card_pos (α:=G)
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp last
  obtain ⟨a,b,sum,keep⟩ := ok.finish card hi zero
  have witness (j : I) : x j = b j + (a.trans (Equiv.neg G)) j := by
    change x j = b j + -a j
    rw [← sub_eq_add_neg,sum]
  refine ⟨⟨(b,a.trans (Equiv.neg G)),witness⟩,mem_fiber.mpr ⟨hist,?_⟩⟩
  intro j hj
  change (run x L P).src j = - -a j
  rw [neg_neg,(keep j hj).1]

/-- Uniform ordered-pair histories admit an output map whose every
fiber has size at most (n-1)^(n-1). The bound in fact applies to
every map obeying the prescribed final sources. -/
theorem history_outputs (card : Fintype.card I = Fintype.card G)
    (nodup : L.Nodup) (len : L.length = Fintype.card G-1)
    (zero : ∑ j, x j = 0) :
    let W := {p : (I ≃ G) × (I ≃ G) // ∀ j, x j = p.1 j + p.2 j}
    let A := histories x L
    A.card = (Fintype.card G).factorial * (Fintype.card G-1).factorial ∧
    (∀ P ∈ A, ∃ p : W, P ∈ fiber x L (fun j => -p.val.2 j)) ∧
    (∀ p : W, (fiber x L (fun j => -p.val.2 j)).card ≤
      (Fintype.card G-1)^(Fintype.card G-1)) := by
  intro W A
  refine ⟨terminal_count x nodup len,fun _ hP => output card nodup len zero hP,?_⟩
  intro p
  have bound := fiber_bound nodup x (fun j => -p.val.2 j)
  rwa [len] at bound

end Counting

/-- A quantitative form of the ordered two-permutation criterion.
The result is stated using only standard types and natural arithmetic. -/
theorem witness_count {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G]
    (card : Fintype.card I = Fintype.card G) (two : 1 < Fintype.card G)
    (x : I → G) (zero : ∑ i, x i = 0) :
    (Fintype.card G).factorial * (Fintype.card G - 1).factorial ≤
      Nat.card {p : (I ≃ G) × (I ≃ G) // ∀ i, x i = p.1 i + p.2 i} *
        (Fintype.card G - 1)^(Fintype.card G - 1) := by
  classical
  have pos : 0 < (univ : Finset I).card := by rw [card_univ,card]; omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  let L := (univ.erase i).toList
  have nodup : L.Nodup := nodup_toList _
  have len : L.length = Fintype.card G-1 := by
    unfold L
    rw [length_toList,card_erase_of_mem hi,card_univ,card]
  let W := {p : (I ≃ G) × (I ≃ G) // ∀ j, x j = p.1 j + p.2 j}
  let cover (p : W) := Counting.fiber x L (fun j => -p.val.2 j)
  obtain ⟨exactCount,complete,cap⟩ := Counting.history_outputs card nodup len zero
  have sub : Counting.histories x L ⊆ univ.biUnion cover := by
    intro P hP
    obtain ⟨p,hp⟩ := complete P hP
    exact mem_biUnion.mpr ⟨p,mem_univ _,hp⟩
  rw [← exactCount]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have bound := sum_le_card_nsmul (univ : Finset W) (fun p => (cover p).card)
    ((Fintype.card G - 1)^(Fintype.card G - 1)) (fun p _ => cap p)
  rw [smul_eq_mul,card_univ] at bound
  rw [Nat.card_eq_fintype_card]
  exact bound

end ModularGame
