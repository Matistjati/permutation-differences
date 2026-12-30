import ModularGame.Reserve.Embedding
import ModularGame.Operational.Short
import ModularGame.Operational.Generators
import ModularGame.Operational.Lists

/-!
# Admissible trials are the specific laws of the three walk algorithms

In particular the controller cannot insert an unproved successful
transition, even on a sample for which we have no useful lower bound
on the probability of acceptance.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Long Samples

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {n T w Λ L M F j : ℕ} {a : Depot I} {x : I → G} {s : Phase I G} {Y : Finset Idx}

abbrev chosen (a : Depot I) (Y : Finset Idx) := a.blocks ∘ (Subtype.val : ↥Y → Idx)

def budget (G : Type*) [Fintype G] (F : ℕ) := seed (Fintype.card G) F

variable [Nonempty I]

inductive Performed (a : Depot I) (x : I → G) (F L w Λ : ℕ) (s : Phase I G)
    (Y : Finset Idx) : (R : Matching I G → Prop) → Spin R → Prop
  | short (ok : s.Q.Valid x) (free : Disjoint s.Q.used s.X)
      (u : Short.Size s.Q s.X w L) (large : w^100 ≤ Λ) :
      Performed a x F L w Λ s Y _ (Operational.short ok free u Λ)
  | flow (b : Idx) (sel : Y = {b}) (D : Finset G) (few : D.card ≤ w)
      (sup : Supply s.Q x s.X (a.blocks b) s.Z)
      (sizes : Sizes s.Q x s.X s.Z (budget G F) w L Λ)
      (gens : Generators x (a.blocks b) D s.Q.holes.card (budget G F) w L) :
      Performed a x F L w Λ s Y _ (Operational.flow sup sizes gens)
  | lists (K : AddSubgroup G) (v : G) (g : ↥Y → ℕ → I) (e : ℕ)
      (sup : Supply s.Q x s.X (middle a.blocks Y) s.Z)
      (sizes : Sizes s.Q x s.X s.Z (budget G F) w L Λ)
      (lists : ListWalk.Lists (middle a.blocks Y) (chosen a Y) g (ListWalk.Span s.Q (budget G F) L))
      (q : QuotientData s.Q x s.X g (ListWalk.Span s.Q (budget G F) L) e
        (QuotientAddGroup.mk' K) (QuotientAddGroup.mk' K v))
      (stats : ListRange s.Q.holes.card (Fintype.card G) (budget G F)
        (Fintype.card ↥Y) e w L) :
      Performed a x F L w Λ s Y _ (Operational.lists sup sizes lists
        (QuotientAddGroup.mk' K) (QuotientAddGroup.mk' K v) stats)

omit [Nonempty I] [AddCommGroup G] [DecidableEq I] in
theorem Offered.nonempty (offer : Offered a F L w Λ s Y) (mp : 0 < s.Q.holes.card) :
    Y.Nonempty := by
  apply card_pos.mp
  have draw := offer.2
  cases h : a.kind <;> rw [h] at draw
  · rw [Pattern.draw] at draw
    omega
  · exact mp.trans_le draw.2.ge

omit [Nonempty I] in
theorem transform {pay : Finset I → Prop} (h : ∀ B, pay B → Pays s.X s.Z a.blocks Y
    (Scale.time w) B) (N : Matching I G)
    (step : Outcome s.Q x w (s.Q.holes.card ⌈/⌉ L) (L*Λ) pay N) :
    Progresses a x L w Λ s Y N := by
  obtain ⟨P,path,ok,same,eq,action⟩ := step
  exact ⟨P,path,ok,same,eq,action.mono le_rfl h⟩

theorem Performed.paid {R : Matching I G → Prop} {trial : Spin R}
    (act : Performed a x F L w Λ s Y R trial) (ne : Y.Nonempty) :
    ∀ N, R N → Progresses a x L w Λ s Y N := by
  cases act with
  | short => exact transform (fun _ h => short_pays ne h.1 h.2)
  | flow b sel =>
    exact transform (fun _ h => long_pays (b := fun _ : Unit => b) (by simp [sel]) h)
  | lists => exact transform (fun _ h => long_pays (b := fun i : ↥Y => i.val)
      (fun i => i.property) h)

def CanTry (a : Depot I) (x : I → G) (F L w Λ : ℕ) (s : Phase I G) (Y : Finset Idx)
    (good : Prop) :=
  ∃ (R : Matching I G → Prop) (trial : Spin R), Performed a x F L w Λ s Y R trial ∧
    (good → 1/64 ≤ trial.mass)

theorem trials {good : Prop}
    (yes : ∀ s j, Open a x F L w Λ s (j+1) → 2*L < s.Q.holes.card →
      ∀ Y, Offered a F L w Λ s Y → CanTry a x F L w Λ s Y good) :
    Supplied a x F L w Λ good (Performed a x F L w Λ) := by
  intro s j ok more Y draw
  obtain ⟨R,t,act,prob⟩ := yes s j ok more Y draw
  exact ⟨R,t,act,act.paid (draw.nonempty (by omega)),prob⟩

omit [Nonempty I] [DecidableEq I] in
theorem narrow {X : Finset I} {d b : ℕ} (h : GoodPool x X b) (le : d ≤ b) :
    GoodPool x X d := by
  obtain ⟨E,ok,cap⟩ := h
  exact ⟨E,ok,(Nat.mul_le_mul_right _ le).trans cap⟩

variable {good : Prop}

theorem Open.short [Fintype I] (u : Open a x F L w Λ s j)
    (stock : Stocked a x F L w Λ)
    (h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card)
    (Y : Finset Idx) (post : good → GoodPool x s.X M) :
    CanTry a x F L w Λ s Y good := by
  obtain ⟨_,first,last⟩ := u.large stock h.toSize
  have setting := h.short_setting first last
  have large := h.logs (i:=100) (by decide)
  have free := (disjoint_union_right.mp u.free).1
  exact ⟨_,_,.short u.ok free setting large,fun hg =>
    Operational.short_probability u.ok free setting large (narrow (post hg) h.entry)⟩

theorem Open.flow (u : Open a x F L w Λ s j)
    (stock : Stocked a x F L w Λ)
    (h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card)
    (offer : Offered a F L w Λ s Y)
    (post : good → GoodPool x s.X (budget G F))
    (count : a.Z.card = poolSize F L w)
    (b : Idx) (sel : Y = {b}) (D : Finset G) (few : D.card ≤ w)
    (gens : Generators x (a.blocks b) D s.Q.holes.card (budget G F) w L) :
    CanTry a x F L w Λ s Y good := by
  have sup := u.supply stock offer
  rw [sel,middle,singleton_biUnion] at sup
  have sizes := u.sizes stock h count
  exact ⟨_,_,.flow b sel D few sup sizes gens,fun hg =>
    Operational.flow_probability sup sizes gens (post hg)⟩

end ModularGame.Reserve
