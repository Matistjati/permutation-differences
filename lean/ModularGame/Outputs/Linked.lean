import ModularGame.Outputs.Node

/-!
# Linking every returned pair to a witness path

The support of the law at each cutoff is contained in the set of
legal executions with the same scalar report. We do not assume that
an arbitrary legal execution has positive probability.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {T w Λ L : ℕ} {r : Report} {c : ℝ} {cost done : ℕ → ℝ}
  {child : Child.{u}} {sub : Branch.{u}} {E : Answers I G} {paid : ℕ → ℝ}

omit [Nonempty I] in
theorem Fourth.limits (u : Fourth x L w c cost done E) (size : Fintype.card I = Fintype.card G) :
    (Report.mk c 1 cost done).Limits := by
  cases u with
  | frequent _ _ emits =>
    exact ⟨emits.process.tends.1.const_add _,emits.process.tends.2⟩
  | light _ cap delivery _ =>
    have lim := delivery.process.tends size cap
    exact ⟨by simpa only [one_mul] using lim.1.add (lim.2.mul_const
      (Expected.allowance (Fintype.card G) L)),lim.2⟩

def Linked (child : Child.{u}) (sub : Branch.{u}) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    ∀ {z : H → H} {r : Report} {E : Answers H H} {paid : ℕ → ℝ}, sub H z r E paid →
      Records (fun b => child H z r b.1 b.2 ∧ ∀ i, z i = b.1 i + b.2 i) r E paid

theorem Node.check (run : Node sub x T w Λ r E paid) (kids : Linked child sub)
    (size : Fintype.card I = Fintype.card G) :
    Records (fun z => Layer child x T w Λ r z.1 z.2) r E paid := by
  cases run with
  | fourth small act =>
    obtain ⟨law,up⟩ := act.check size
    exact (Records.basic law (up.settles law) (act.limits size)).weaken
      (fun _ path => .fourth small path)
  | @heavy L M H d c cost done E large counts inside act =>
    have lim : (Report.mk c 1 cost done).Limits := act.process.tends
    have law : Law (fun b => ∃ z, Hierarchy.Route H x w (Fintype.card G)
      (Hierarchy.start d) b.1 b.2 z) done E := act.law size
    have up : Grows E := act.mono size
    apply ((Records.basic law (up.settles law) lim).add _).weaken
    rintro z ⟨_,path⟩
    exact .heavy large counts rfl inside act.process path
  | short large stop act =>
    obtain ⟨law,up⟩ := act.check size
    exact ((Records.basic law (up.settles law) (act.run.check size).1).add _).weaken
      (fun _ path => .short large stop path)
  | @walk L M F S r k E h act =>
    obtain ⟨law,lim⟩ := act.restarted
    obtain ⟨⟨cut,_,_,hi,_⟩,lo⟩ := act.used.check
    have ends := (cut.add (initCap (Fintype.card G) L Λ)).retry lo hi
    exact (Records.basic (r:=(r.add (initCap (Fintype.card G) L Λ)).retry) law lim ends).weaken (fun _ path => .walk h path)
  | subgroup h d post calls =>
    have children := fun i => kids _ (calls i)
    have joint := post.check children (fun _ _ hz => hz.2)
    apply (joint.add _).weaken
    rintro _ ⟨_,⟨a,ok,rfl⟩,sums,reply⟩
    exact .subgroup h d post.post (fun i => (ok i).1) sums reply

theorem linked (w Λ j : ℕ) : Linked (program.{u} w Λ j) (nested w Λ j) := by
  induction j with
  | zero =>
    intro H _ _ _ z r E paid run
    exact False.elim run
  | succ j ih =>
    intro H _ _ _ z r E paid run
    rw [nested] at run
    simp only [program]
    exact (run.check ih rfl).weaken (fun a h => ⟨h,h.sum⟩)

end ModularGame.Outputs
