import ModularGame.Outputs.Converge
import ModularGame.Outputs.Correction

/-!
# From a partial matching to an output on a sampled branch

At the hard stop a failed sequence of walk trials returns no answer.
On success we use the correction law for exactly the reached state.
The early placement cut, trial law and correction law use the choices
from the same process, including their dependence on earlier states.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

variable {A B : Type*} {P : A → Prop} {Q : B → Prop} {p : ℝ} {μ : (A → ℝ) → ℝ}
  {F : A → Kernel B} {r : A → ℕ → ℝ} {s : ℕ → ℝ} {E : Kernel A}

theorem bind_grows (law : Law P s E) (up : Grows E)
    (out : ∀ a, P a → Law Q (r a) (F a) ∧ Grows (F a)) :
    Law Q (fun t => E t (fun a => r a t)) (thenDraw E F) ∧ Grows (thenDraw E F) :=
  ⟨law.bind (fun a h => (out a h).1),up.bind law (fun a h => (out a h).1)
    (fun a h => (out a h).2)⟩

theorem fixed_law (law : Moment P p μ) (hi : p ≤ 1) :
    Law P (fun _ => p) (fun _ => μ) := fun _ => ⟨law,hi⟩

section
variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I] {x y : I → G} {Q : Matching I G}
  {S : Finset G} {X : Finset I} {T w Λ L M F : ℕ} {k : Kit I}
  {h : Setup x S T w Λ L M F} {r : Report} {E : Answers I G}

def Flown (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I) (y : I → G)
    (Q : Matching I G) (r : Report) (E : Answers I G) :=
  let P := k.control x y X F L w Λ
  let s := k.beginAt X Q
  ∃ (p c : ℝ) (K : (Phase (I ⊕ I) G → ℝ) → ℝ) (f : Phase (I ⊕ I) G → Report)
      (g : Phase (I ⊕ I) G → Answers I G),
    P.Terminal (attemptCharge (Sum.elim x y) w L) s (blockCount L Λ) p c K ∧
    (∀ t, P.Route s (blockCount L Λ) t → Corrects h y t.Q (f t) (g t)) ∧
    r = (Report.mix K f).add c ∧ E = thenDraw (fun _ => K) g

theorem flown (run : Flight h k X y Q r) : ∃ E, Flown h k X y Q r E := by
  classical
  obtain ⟨p,c,K,f,term,respond,eq⟩ := run
  choose! g choices using (fun t ht => (respond t ht).emits)
  exact ⟨_,p,c,K,f,g,term,choices,eq,rfl⟩

theorem Flown.flight (run : Flown h k X y Q r E) : Flight h k X y Q r := by
  obtain ⟨p,c,K,f,_,term,respond,eq,_⟩ := run
  exact ⟨p,c,K,f,term,fun t h => (respond t h).resolves,eq⟩

def Ended (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I) (y : I → G)
    (Q : Matching I G) (z : Pair I G) :=
  ∃ (s : Phase (I ⊕ I) G) (tail : Report),
    (k.control x y X F L w Λ).Route (k.beginAt X Q) (blockCount L Λ) s ∧
    Completed h y s.Q tail z.1 z.2

theorem Flown.check (run : Flown h k X y Q r E) :
    Law (Ended h k X y Q) r.done E ∧ Grows E := by
  let _ := Support.finite_matching (I ⊕ I) G
  obtain ⟨p,c,K,f,g,term,respond,rfl,rfl⟩ := run
  apply bind_grows (r:=fun t => (f t).done)
    (fixed_law term.law term.charged.run.bounds.2.1) (Grows.fixed K)
  intro t ht
  have act := respond t ht
  have child : Law (fun z => Completed h y t.Q (f t) z.1 z.2) (f t).done (g t) := act.law
  exact ⟨child.weaken _ (fun _ hz => ⟨t,f t,ht,hz⟩), fun _ nn => act.mono nn⟩

def Sampled (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I)
    (r : Report) (E : Answers I G) :=
  ∃ (y : I → G) (c : ℝ) (cost done : ℕ → ℝ) (eval : (Matching I G → ℝ) → ℝ)
      (cut : (Matching I G → ℝ) → ℕ → ℝ) (f : Matching I G → Report) (g : Matching I G → Answers I G),
    Loaded h k X y ∧
    Started y F L (startHoles F L) w c cost done eval cut ∧
    (∀ Q, (f Q).Limits) ∧
    (∀ Q, EarlyRoute y F L (startHoles F L) w Q → Flown h k X y Q (f Q) (g Q)) ∧
    r = follow c cost eval cut f ∧ E = thenDraw (fun t u => cut u t) g

theorem sampled (run : ForSample h k X r) : ∃ E, Sampled h k X r E := by
  classical
  obtain ⟨y,load,c,cost,done,eval,cut,f,early,lim,act,eq⟩ := run
  choose! g choices using (fun t ht => flown (act t ht))
  exact ⟨_,y,c,cost,done,eval,cut,f,g,load,early,lim,choices,eq,rfl⟩

theorem Sampled.sample (run : Sampled h k X r E) : ForSample h k X r := by
  obtain ⟨y,c,cost,done,eval,cut,f,_,load,early,lim,act,eq,_⟩ := run
  exact ⟨y,load,c,cost,done,eval,cut,f,early,lim,fun t ht => (act t ht).flight,eq⟩

def Stopped (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I) (r : Report)
    (z : Pair I G) :=
  ∃ y Q, Loaded h k X y ∧
    Continue y F L (startHoles F L) w (Flight h k X y) r ∧
    EarlyRoute y F L (startHoles F L) w Q ∧ Ended h k X y Q z

theorem Sampled.check (run : Sampled h k X r E) :
    Law (Stopped h k X r) r.done E ∧ Grows E := by
  obtain ⟨y,c,cost,done,eval,cut,f,g,load,early,lim,act,rfl,rfl⟩ := run
  let e : Kernel (Matching I G) := fun t u => cut u t
  have law : Law (EarlyRoute y F L (startHoles F L) w) done e :=
    early.1.cut_law h.indexed (light_cap _ _)
  have up : Grows e := fun _ nn => early.1.cut_mono h.indexed (light_cap _ _) nn
  apply bind_grows (r:=fun Q => (f Q).done) law up
  intro Q route
  obtain ⟨out,next⟩ := (act Q route).check
  refine ⟨out.weaken _ ?_,next⟩
  intro z hz
  exact ⟨y,Q,load,⟨c,cost,done,eval,cut,f,early,lim,fun t ht => (act t ht).flight,rfl⟩,route,hz⟩

theorem Sampled.positive (run : Sampled h k X r E) {t : ℕ} (a : Pair I G)
    (pos : 0 < mass (E t) a) : 0 < r.chance := by
  obtain ⟨law,up⟩ := run.check
  have smaller := (up.prob law).ge_of_tendsto run.sample.check.1.2 t
  refine pos.trans_le (le_trans ?_ smaller)
  unfold mass
  apply cut_upper (law t).1
  intro b _
  split <;> norm_num

end
end ModularGame.Outputs
