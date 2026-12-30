import ModularGame.Reserve.Output

/-!
# Outputs of template correction at a finite retry cutoff

A single choice of a completion at each reachable successful state
serves for every cutoff. The one-block payoff is zero at failure,
and retry uses the very same failure probability as the cost account.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Reserve
open Matching Template Hierarchy

namespace CorrectionKernel
variable {A B : Type*}

theorem tree (l : Law A) : Support.Moment l.reaches 1 l.mean := by
  induction l with
  | atom a => exact Support.Moment.point (a:=a) rfl
  | spend _ _ _ ih => exact ih
  | draw ι S p a ih =>
    have step := (Support.Moment.sum S (p:=fun _ => 1) (eval:=fun i => (a i).mean)
      (valid:=(Law.draw ι S p a).reaches)
      (fun i hi => (ih i).weaken (fun _ hz => ⟨i,hi,hz⟩))).div (Nat.cast_nonneg S.card)
    have mass : (∑ _i ∈ S, (1:ℝ)) / S.card = 1 := by
      rw [sum_const,nsmul_eq_mul,mul_one,div_self (by positivity)]
    rw [mass] at step
    exact step

def payoff (l : Law A) (p : A → Prop) (send : A → B) (f : B → ℝ) :=
  l.mean fun a => if p a then f (send a) else 0

def eval (l : Law A) (p : A → Prop) (send : A → B) (t : ℕ) (f : B → ℝ) :=
  l.restart p (payoff l p send f) t

theorem once (l : Law A) (p : A → Prop) (send : A → B) {valid : B → Prop}
    (ok : ∀ a, l.reaches a → p a → valid (send a)) :
    Support.Moment valid (l.prob p) (payoff l p send) :=
  bind_law (tree l) (g:=fun a => if p a then 1 else 0)
    (f:=fun a f => if p a then f (send a) else 0)
    (fun a ha => Support.Moment.event (p a) (ok a ha))

theorem law (l : Law A) (p : A → Prop) (send : A → B) {valid : B → Prop}
    (ok : ∀ a, l.reaches a → p a → valid (send a)) (j : ℕ) :
    Support.Moment valid (l.restart p (l.prob p) j) (eval l p send j) ∧
      l.restart p (l.prob p) j ≤ 1 := by
  have nn := sub_nonneg.mpr (l.prob_le p)
  induction j with
  | zero => exact ⟨Support.Moment.zero _,zero_le_one⟩
  | succ j ih =>
    refine ⟨add_law (once l p send ok) (weight_law ih.1 nn),?_⟩
    rw [Law.restart]
    linarith only [mul_le_mul_of_nonneg_left ih.2 nn]

theorem mono (l : Law A) (p : A → Prop) (send : A → B)
    {f : B → ℝ} (nn : ∀ a, 0 ≤ f a) : Monotone (fun j => eval l p send j f) := by
  have pos : 0 ≤ payoff l p send f := by
    apply l.lower
    intro a _
    split
    · exact nn _
    exact le_rfl
  apply monotone_nat_of_le_succ
  intro j
  unfold eval
  induction j with
  | zero => simpa [Law.restart] using pos
  | succ j ih =>
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (l.prob_le p)))

end CorrectionKernel

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching (I ⊕ I) G}
  {S : Finset G} {T w Λ L M F : ℕ}

def Corrects (h : Setup x S T w Λ L M F) (y : I → G) (Q : Matching (I ⊕ I) G)
    (r : Report) (E : ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ) :=
  ∃ (P : Problem G) (B : State G) (l : Law (State G))
      (send : State G → (I ≃ G) × (I ≃ G)),
    IsProblem h.size.scales x S P ∧ Represents Q (Sum.elim x y) B ∧ Within P B ∧
    Correction P B x l ∧ r = correctionReport P l ∧
    (∀ N, l.reaches N → finished P N → ∃ z,
      Finish N P.L x (send N).1 (send N).2 z ∧ z ≤ P.finish) ∧
    E = CorrectionKernel.eval l (finished P) send

variable {h : Setup x S T w Λ L M F} {r : Report}
  {E : ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}

theorem Resolves.emits (q : Resolves h y Q r) : ∃ E, Corrects h y Q r E := by
  obtain ⟨P,B,l,prob,rep,within,act,eq⟩ := q
  let _ : Nonempty (I ≃ G) := ⟨Fintype.equivOfCardEq h.indexed⟩
  choose! a b complete using act.terminal
  exact ⟨_,P,B,l,(fun N => (a N,b N)),prob,rep,within,act,eq,complete,rfl⟩

theorem Corrects.resolves (u : Corrects h y Q r E) : Resolves h y Q r := by
  obtain ⟨P,B,l,_,prob,rep,within,act,eq,_⟩ := u
  exact ⟨P,B,l,prob,rep,within,act,eq⟩

theorem Corrects.law (u : Corrects h y Q r E) (t : ℕ) :
    Support.Moment (fun z => Completed h y Q r z.1 z.2) (r.done t) (E t) ∧ r.done t ≤ 1 := by
  obtain ⟨P,B,l,send,prob,rep,within,act,rfl,output,rfl⟩ := u
  apply CorrectionKernel.law
  intro N reached done
  obtain ⟨z,finish,small⟩ := output N reached done
  exact ⟨P,B,l,N,z,prob,rep,within,act,rfl,reached,done,finish,small⟩

theorem Corrects.mono (u : Corrects h y Q r E)
    {f : (I ≃ G) × (I ≃ G) → ℝ} (nn : ∀ a, 0 ≤ f a) : Monotone (fun j => E j f) := by
  obtain ⟨P,_,l,send,_,_,_,_,_,_,rfl⟩ := u
  exact CorrectionKernel.mono l (finished P) send nn

end ModularGame.Reserve
