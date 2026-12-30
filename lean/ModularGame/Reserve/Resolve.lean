import ModularGame.Reserve.Correct
import ModularGame.Reserve.Prices
import ModularGame.Reserve.Report
import ModularGame.Template.Main
import ModularGame.Template.Standard

/-!
# Applying correction to an arbitrary terminal state

The data common to the middle and final stages are collected in Setup.
Only the prescribed size interval on the remaining holes and the index
domain are required of an output of the walk or subgroup phase.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Template Hierarchy

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching (I ⊕ I) G}
  {S : Finset G} {A : Finset I} {n T w Λ L M F : ℕ}

def Size.scales (h : Size n T w Λ L M F) : Scales n :=
  Scales.standard h.lo h.hi h.wp h.big h.base h.room h.len h.cut h.bottom h.top

structure Setup (x : I → G) (S : Finset G) (T w Λ L M F : ℕ) : Prop where
  size : Size (Fintype.card G) T w Λ L M F
  indexed : Fintype.card I = Fintype.card G
  zero : ∑ i, x i = 0
  many : Fintype.card G ≤ 4*(light univ x F).card
  few : 64*S.card ≤ L
  targets : ∀ g ∈ S, F ≤ freq univ x g ∧ freq univ x g ≤ M

def correctionReport (P : Problem G) (l : Law (State G)) : Report :=
  ⟨meanFee P l,1,l.restart (finished P) (fee P l),l.restart (finished P) (l.prob (finished P))⟩

def finalCap (n L Λ : ℕ) := (Λ:ℝ)^5*n*L

def Resolves (h : Setup x S T w Λ L M F) (y : I → G) (Q : Matching (I ⊕ I) G)
    (r : Report) :=
  ∃ (P : Problem G) (B : State G) (l : Law (State G)),
    IsProblem h.size.scales x S P ∧ Represents Q (Sum.elim x y) B ∧ Within P B ∧
    Correction P B x l ∧ r = correctionReport P l

variable {h : Setup x S T w Λ L M F} {r : Report}

omit [DecidableEq I] in
theorem Setup.light_top (a : Setup x S T w Λ L M F) :
    Fintype.card G ≤ 4*(light univ x M).card := by
  apply a.many.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨inc,cap⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨inc,cap.trans a.size.top⟩

theorem Setup.resolve (a : Setup x S T w Λ L M F)
    (sub : Substitution x y A S (allowance F L w Λ))
    (ok : Q.Valid (Sum.elim x y)) (inside : Q.used ⊆ univ.disjSum A)
    (low : L ≤ Q.holes.card) (high : Q.holes.card ≤ 2*L) :
    ∃ r, Resolves a y Q r := by
  obtain ⟨P,prob⟩ := problem a.size.scales a.indexed a.light_top a.few
    (fun g hg => (a.targets g hg).1)
  obtain ⟨B,rep,within⟩ := sub.correction prob a.size.limit ok inside low high
  obtain ⟨l,action⟩ := Template.correct a.indexed a.zero prob.2.1 within
  exact ⟨_,P,B,l,prob,rep,within,action,rfl⟩

def Witness (x : I → G) := ∃ a b : I ≃ G, ∀ i, x i = a i + b i

theorem Resolves.result (q : Resolves h y Q r) :
    r.Limits ∧ r.chance = 1 ∧ r.pay ≤ finalCap (Fintype.card G) L Λ ∧ Witness x := by
  obtain ⟨P,B,l,prob,_,_,action,rfl⟩ := q
  refine ⟨⟨action.account.expected,action.account.success⟩,rfl,?_,action.result⟩
  have eq := prob.1
  have wp : 1024 ≤ P.w := by rw [eq]; exact h.size.wp
  have base : P.w^200 ≤ Λ := by rw [eq]; exact h.size.base
  have z : P.Z = Λ^2*P.w^54 := by rw [eq]; rfl
  have work := action.work wp base z
  rw [eq] at work
  exact work

end ModularGame.Reserve
