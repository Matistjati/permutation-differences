import ModularGame.Outputs.Linked
import ModularGame.Outputs.Dense

/-!
# Distributions for all three choices of construction

A scalar result can be refined to a tree with the same charge envelope.
Only the existence of some legal route is used from the scalar result.
The actual law supplies paths, including a positive-probability return
at a finite cutoff. The joint law chooses fresh randomness for separate
recursive calls.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve Adaptive

universe u v
abbrev Machine (I G : Type*) := Report → Answers I G → (ℕ → ℝ) → Prop

variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w Λ : ℕ}
  {P : Algorithm I G} {M : Machine I G} {B : ℝ}

def Emits (P : Algorithm I G) (r : Report) (z : Pair I G) :=
  P z.1 z.2 r.pay r.cost r.done

def Refines (P : Algorithm I G) (M : Machine I G) :=
  ∀ (a b : I ≃ G) (c : ℝ) (cost done : ℕ → ℝ),
    P a b c cost done → ∃ E paid, M ⟨c,1,cost,done⟩ E paid ∧
      Records (Emits P ⟨c,1,cost,done⟩) ⟨c,1,cost,done⟩ E paid

def fifthTree (x : I → G) (w Λ : ℕ) : Machine I G := fun r E paid =>
  ∃ (_ : Nonempty I), Node (nested w Λ (w-1)) x (rounded (Fintype.card G)) w Λ r E paid

theorem refine_fifth (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (w : ℕ) (lp : 0 < Λ) : Refines (Fifth x w Λ) (fifthTree x w Λ) := by
  rintro a b c cost done ⟨ne,run⟩
  let _ : Nonempty I := ne
  obtain ⟨E,paid,tree⟩ := node (lifts w lp (w-1)) (round_pos _ Fintype.card_pos) lp zero run
  exact ⟨E,paid,⟨ne,tree⟩,(tree.check (linked w Λ (w-1)) size).weaken
    (fun z hz => ⟨ne,hz⟩)⟩

inductive frequentTree (x : I → G) (w : ℕ) :
    Report → Answers I G → (ℕ → ℝ) → Prop
  | run {H : Hierarchy.Profile G (J x)} {d : G} {E : Answers I G}
      {c : ℝ} {cost done : ℕ → ℝ}
      (counts : H.f = freq univ x) (high : Top H.f (univ.image x) H.Y (J x))
      (inside : d ∈ H.Y)
      (proc : Hierarchy.Emits H x w (Fintype.card G) (Hierarchy.start d) c cost done E) :
      frequentTree x w ((Report.mk c 1 cost done).add (↑(Fintype.card G*w:ℕ):ℝ)) E
        (fun t => (↑(Fintype.card G*w:ℕ):ℝ)+cost t)

theorem refine_frequent (size : Fintype.card I = Fintype.card G) (x : I → G) (w : ℕ) :
    Refines (Adaptive.Frequent x w) (frequentTree x w) := by
  intro a b c cost done run
  cases run with
  | @run H d _ _ _ c cost done counts top inside proc route =>
    obtain ⟨E,act⟩ := proc.emits
    have lim : (Report.mk c 1 cost done).Limits := proc.tends
    have law : Law (fun b => ∃ z, Hierarchy.Route H x w (Fintype.card G)
      (Hierarchy.start d) b.1 b.2 z) done E := act.law size
    have up : Grows E := act.mono size
    refine ⟨E,_,.run counts top inside act,?_⟩
    apply ((Records.basic law (up.settles law) lim).add _).weaken
    rintro z ⟨_,path⟩
    exact Adaptive.Frequent.run counts top inside proc path

def denseTree (x : I → G) (w : ℕ) : Machine I G := fun r E paid =>
  Support.Emits x w (Matching.empty I G) r.pay r.cost r.done E ∧
  paid = r.cost ∧ r.chance = 1

theorem refine_dense (size : Fintype.card I = Fintype.card G) (x : I → G) (w : ℕ) :
    Refines (Adaptive.Dense x w) (denseTree x w) := by
  rintro a b c cost done ⟨proc,path⟩
  obtain ⟨E,act⟩ := proc.emits
  have lim : (Report.mk c 1 cost done).Limits := proc.tends size
  have law : Law (fun b => Support.Route x w (Matching.empty I G) b.1 b.2) done E :=
    act.law size
  have up : Grows E := act.mono size
  exact ⟨E,cost,⟨act,rfl,rfl⟩,(Records.basic law (up.settles law) lim).weaken
    (fun z hz => ⟨proc,hz⟩)⟩

def selected (x : I → G) (w Λ : ℕ) : Machine I G :=
  let T := rounded (Fintype.card G)
  if T ≤ J x ∧ T*support x ≤ Fintype.card G then fifthTree x w Λ else
  if J x*support x ≤ Fintype.card G then frequentTree x w else denseTree x w

theorem refine_selected (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (w : ℕ) (lp : 0 < Λ) :
    Refines (select x w (rounded (Fintype.card G)) (Fifth x w Λ)) (selected x w Λ) := by
  simp only [selected,select]
  split
  · exact refine_fifth size zero w lp
  split
  · exact refine_frequent size x w
  exact refine_dense size x w

end ModularGame.Outputs
