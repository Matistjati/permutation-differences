import ModularGame.Cutoff.Correction
import ModularGame.Cutoff.Early

/-!
# Common cutoffs for the walk continuation on a sampled pool

The bounded walk controller has its original terminal law and charge.
Each reached phase gets a correction with all requests capped. Before
the controller, acquisition is also subject to that same cutoff.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

section Fixed

variable {A B : Type*} {P : A → Prop} {R : B → Prop} {p c : ℝ} {μ : (A → ℝ) → ℝ}

/-- The whole type of phase records need not be finite. The same
terminal law is used on both sides, so its convergence rule suffices. -/
theorem common_fixed (law : Moment P p μ) {u v : ℕ → A → ℝ}
    (both : ∀ i, P i → Common (fun t => u t i) (fun t => v t i)) :
    Common (fun t => μ (u t)) (fun t => μ (v t)) := by
  classical
  unfold Common at both
  choose! g lim using both
  exact ⟨μ g,law.tends (u:=u) (v:=g) (fun i hi => (lim i hi).1),
    law.tends (u:=v) (v:=g) (fun i hi => (lim i hi).2)⟩

theorem bind_fixed (law : Moment P p μ) (hi : p ≤ 1) (pos : 0 ≤ c)
    {f g : A → Run B} (next : ∀ i, P i → Same R (f i) (g i)) :
    Same R ((fixed μ c).bind f) ((fixed μ c).bind g) := by
  have cmp := static law hi pos
  refine ⟨cmp.left.bind (r:=fun i => (f i).done) (F:=fun i => (f i).out)
      (fun i hi => (next i hi).left),
    cmp.right.bind (r:=fun i => (g i).done) (F:=fun i => (g i).out)
      (fun i hi => (next i hi).right),?_,?_,?_⟩
  · exact (Common.const c).add (common_fixed law
      (u:=fun t i => (f i).charge t) (v:=fun t i => (g i).charge t)
      (fun i hi => (next i hi).fees))
  · intro test
    exact common_fixed law (u:=fun t i => (f i).out t test)
      (v:=fun t i => (g i).out t test) (fun i hi => (next i hi).tests test)
  intro t
  exact add_nonneg pos (cut_nonnegative law (fun i hi => (next i hi).nn t))

end Fixed

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I] {x y : I → G} {Q : Matching I G}
  {S : Finset G} {X : Finset I} {T w Λ L M F : ℕ} {k : Kit I}
  {h : Setup x S T w Λ L M F} {r : Report} {E : Answers I G}

def Flew (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I) (y : I → G)
    (Q : Matching I G) (b : Run (Pair I G)) :=
  let P := k.control x y X F L w Λ
  let s := k.beginAt X Q
  ∃ (p c : ℝ) (K : (Phase (I ⊕ I) G → ℝ) → ℝ)
      (g : Phase (I ⊕ I) G → Run (Pair I G)),
    P.Terminal (attemptCharge (Sum.elim x y) w L) s (blockCount L Λ) p c K ∧
    (∀ t, P.Route s (blockCount L Λ) t → Corrected h y t.Q (g t)) ∧
    b = (fixed K c).bind g

theorem fly (run : Flown h k X y Q r E) :
    ∃ b, Flew h k X y Q b ∧ Same (Sums x) ⟨E,r.cost⟩ b := by
  classical
  let _ := finite_matching (I ⊕ I) G
  obtain ⟨p,c,K,f,g,term,respond,rfl,rfl⟩ := run
  choose! tail valid agree using fun t ht => correct (respond t ht)
  refine ⟨_,⟨p,c,K,tail,term,valid,rfl⟩,?_⟩
  exact bind_fixed term.law term.charged.run.bounds.2.1 (charged_bound term.charged).1
    (f:=fun t => ⟨g t,(f t).cost⟩) (g:=tail) agree

def WithPool (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I)
    (b : Run (Pair I G)) :=
  ∃ (y : I → G) (a : Run (Matching I G)) (g : Matching I G → Run (Pair I G)),
    Loaded h k X y ∧
    (let Z := light univ y F
     Acquired y Z w (min F Z.card) (8*L) (startHoles F L) (Matching.empty I G) a) ∧
    (∀ Q, EarlyRoute y F L (startHoles F L) w Q → Flew h k X y Q (g Q)) ∧
    b = a.bind g

theorem with_pool (run : Sampled h k X r E) :
    ∃ b, WithPool h k X b ∧ Same (Sums x) ⟨E,r.cost⟩ b := by
  classical
  let _ := finite_matching I G
  obtain ⟨y,c,cost,done,eval,cut,f,g,load,early,_,act,rfl,rfl⟩ := run
  obtain ⟨a,placed,first⟩ := acquire early.1 h.indexed (light_cap _ _)
  choose! tail valid agree using fun Q route => fly (act Q route)
  refine ⟨_,⟨y,a,tail,load,placed,valid,rfl⟩,?_⟩
  exact first.bind (f:=fun Q => ⟨g Q,(f Q).cost⟩) (g:=tail) agree

def Tried (h : Setup x S T w Λ L M F) (k : Kit I) (b : Run (Pair I G)) :=
  ∃ (pk : Reserve.Packed x univ S (Fintype.card G) M F L w Λ k)
      (g : Finset I → Run (Pair I G)),
    (∀ D, D ⊆ k.pop → D.card = poolSize F L w → WithPool h k D (g D)) ∧
    b = (fixed (Long.samplePool k.pop (poolSize F L w) pk.start).next 0).bind g

theorem try_pool (run : Pool h k r E) :
    ∃ b, Tried h k b ∧ Same (Sums x) ⟨E,r.cost⟩ b := by
  classical
  obtain ⟨pk,f,g,all,rfl,rfl⟩ := run
  let D := Long.samplePool k.pop (poolSize F L w) pk.start
  choose! tail valid agree using fun X sub len => with_pool (all X sub len)
  refine ⟨_,⟨pk,tail,valid,rfl⟩,?_⟩
  have cmp := bind_fixed D.moment le_rfl (le_refl (0:ℝ))
    (f:=fun X => ⟨g X,(f X).cost⟩) (g:=tail) (fun X h => agree X h.1 h.2)
  simpa only [fixed,Run.bind,Report.mix,zero_add] using cmp

end ModularGame.Cutoff
