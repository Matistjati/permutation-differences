import ModularGame.Reserve.Series

/-!
# Witnesses from positive-probability branches

The witnesses used by the final theorem include the trace of the
actual successful attempt. The charge bound concerns all attempts
and need not hold separately on this particular branch.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Template Hierarchy

theorem positive_test {A : Type*} [Finite A] {P : A → Prop} {p : ℝ} {K : (A → ℝ) → ℝ}
    {f : A → ℝ} (law : Support.Moment P p K) (ok : 0 < K f) :
    ∃ a, P a ∧ 0 < Support.mass K a ∧ 0 < f a := by
  by_contra! no
  have cmp : K f ≤ K (fun _ => 0) :=
    (restrict_positive law).mono (fun a ha => no a ha.1 ha.2)
  rw [law.constant,mul_zero] at cmp
  exact ok.not_ge cmp

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching I G}
  {S : Finset G} {X : Finset I} {T w Λ L M F : ℕ} {k : Kit I}
  {h : Setup x S T w Λ L M F} {r : Report} {a b : I ≃ G}

def Completed (h : Setup x S T w Λ L M F) (y : I → G) (Q : Matching (I ⊕ I) G)
    (r : Report) (a b : I ≃ G) :=
  ∃ (P : Problem G) (B : State G) (l : Law (State G)) (N : State G) (z : ℕ),
    IsProblem h.size.scales x S P ∧ Represents Q (Sum.elim x y) B ∧ Within P B ∧
    Correction P B x l ∧ r = correctionReport P l ∧ l.reaches N ∧
    finished P N ∧ Finish N P.L x a b z ∧ z ≤ P.finish

theorem Resolves.completed {U : Matching (I ⊕ I) G} (q : Resolves h y U r) :
    ∃ a b, Completed h y U r a b := by
  obtain ⟨P,B,l,prob,rep,within,act,eq⟩ := q
  obtain ⟨N,reach,done⟩ := Law.hits ((by norm_num : (0:ℝ) < 1/2).trans_le act.account.chance)
  obtain ⟨a,b,c,finish,small⟩ := act.terminal N reach done
  exact ⟨a,b,P,B,l,N,c,prob,rep,within,act,eq,reach,done,finish,small⟩

theorem Completed.sum {U : Matching (I ⊕ I) G} (q : Completed h y U r a b) :
    ∀ i, x i = a i + b i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,finish,_⟩ := q
  exact finish.result

variable [Nonempty I]

def WalkOutput (h : Setup x S T w Λ L M F) (k : Kit I) (r : Report) (a b : I ≃ G) :=
  ∃ (pk : Packed x univ S (Fintype.card G) M F L w Λ k) (samples : Finset I → Report)
      (X : Finset I) (y : I → G) (Q : Matching I G) (s : Phase (I ⊕ I) G) (tail : Report),
    (∀ D, D ⊆ k.pop → D.card = poolSize F L w → ForSample h k D (samples D)) ∧
    r = Report.mix (Long.samplePool k.pop (poolSize F L w) pk.start).next samples ∧
    0 < Support.mass (Long.samplePool k.pop (poolSize F L w) pk.start).next X ∧
    X ⊆ k.pop ∧ X.card = poolSize F L w ∧ 0 < (samples X).chance ∧
    Loaded h k X y ∧ Continue y F L (startHoles F L) w (Flight h k X y) (samples X) ∧
    EarlyRoute y F L (startHoles F L) w Q ∧
    (k.control x y X F L w Λ).Route (k.beginAt X Q) (blockCount L Λ) s ∧
    Completed h y s.Q tail a b

theorem UsingKit.output (run : UsingKit h k r) : ∃ a b, WalkOutput h k r a b := by
  let _ := Support.finite_matching I G
  let _ := Support.finite_matching (I ⊕ I) G
  have pos : 0 < r.chance := lt_of_lt_of_le (by norm_num) run.check.2
  obtain ⟨pk,samples,all,rfl⟩ := run
  obtain ⟨X,⟨sub,sz⟩,draw,active⟩ := positive_test (f:=fun D => (samples D).chance)
    (Long.samplePool k.pop (poolSize F L w) pk.start).moment pos
  obtain ⟨y,load,start⟩ := all X sub sz
  have again := start
  obtain ⟨_,_,_,_,_,mid,early,_,next,eq⟩ := again
  have positive := active
  rw [eq] at positive
  obtain ⟨Q,path,_,yes⟩ := positive_test (f:=fun q => (mid q).chance)
    early.2.2.2.2.1 positive
  obtain ⟨_,_,K,last,term,later,eq⟩ := next Q path
  have chance := Report.mix_chance term.law (f:=last) (fun s hs => (later s hs).result.2.1)
  rw [eq,Report.add] at yes
  dsimp only at yes
  rw [chance] at yes
  obtain ⟨s,route⟩ := term.charged.run.route yes
  obtain ⟨a,b,done⟩ := (later s route).completed
  exact ⟨a,b,pk,samples,X,y,Q,s,last s,all,rfl,draw,sub,sz,active,load,start,path,route,done⟩

theorem WalkOutput.sum (run : WalkOutput h k r a b) : ∀ i, x i = a i + b i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := run
  exact done.sum

theorem WalkOutput.used (run : WalkOutput h k r a b) : UsingKit h k r := by
  obtain ⟨pk,samples,_,_,_,_,_,all,eq,_⟩ := run
  exact ⟨pk,samples,all,eq⟩

def DirectOutput (x : I → G) (F L w : ℕ) (r : Report) (a b : I ≃ G) :=
  DirectRun x F L w r ∧
  ∃ (Q : Matching I G) (z : ℕ), EarlyRoute x F L (2*L) w Q ∧ Support.Finished Q x a b z

omit [Nonempty I] in
theorem DirectRun.output (run : DirectRun x F L w r) : ∃ a b, DirectOutput x F L w r a b := by
  let _ := Support.finite_matching I G
  have term := run
  obtain ⟨_,_,_,_,_,_,early,_,next,_⟩ := term
  obtain ⟨Q,_,route⟩ := early.2.2.2.2.1.exists_positive zero_lt_one
  obtain ⟨a,b,c,finish,_⟩ := next Q route
  exact ⟨a,b,run,Q,c,route,finish⟩

omit [Nonempty I] in
theorem DirectOutput.sum (run : DirectOutput x F L w r a b) : ∀ i, x i = a i + b i := by
  obtain ⟨_,_,_,_,finish⟩ := run
  exact finish.1

end ModularGame.Reserve
