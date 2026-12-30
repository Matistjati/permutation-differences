import ModularGame.Reserve.Continue

/-!
# A single attempt, including the first-label sample

A sample is drawn without replacement from the fixed population.
For each outcome, all early placements and every attempted walk are
charged, even if the sample fails the Fourier test. Acceptance of an
attempt implies that correction can return the desired permutations.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Support

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I] {x y : I → G} {Q : Matching I G}
  {S : Finset G} {X : Finset I} {T w Λ L M F : ℕ} {k : Kit I}
  {h : Setup x S T w Λ L M F} {r : Report}

def Loaded (_h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I) (y : I → G) :=
  Substitution x y (k.mark X) S (allowance F L w Λ) ∧
  Early y F L (startHoles F L) w ∧
  ∀ Q, EarlyRoute y F L (startHoles F L) w Q →
    Open (k.depot univ X) (Sum.elim x y) F L w Λ (k.beginAt X Q) (blockCount L Λ)

def ForSample (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I) (r : Report) :=
  ∃ y, Loaded h k X y ∧ Continue y F L (startHoles F L) w (Flight h k X y) r

omit [Nonempty I] in
theorem Packed.load (p : Packed x univ S (Fintype.card G) M F L w Λ k)
    (room : L/64 ≤ S.card) (sub : X ⊆ k.pop) (len : X.card = poolSize F L w) :
    ∃ y, Loaded h k X y := by
  have cap := (p.marked sub len h.size).2
  have enough : (k.mark X).card ≤ S.card * allowance F L w Λ := by
    have copies := h.size.copies.trans (Nat.mul_le_mul_right _ room)
    omega
  have few := h.few
  have low := h.size.wp
  have thin := h.size.early_mass (b:=(k.mark X).card) (s:=S.card) (by omega) (by omega)
  obtain ⟨y,swap,early,post⟩ := early_replaced h.indexed h.size.big (by omega) h.many
    h.size.fp h.size.initial_num h.size.start_cap thin (fun g hg => (h.targets g hg).2) enough
  refine ⟨y,swap,early,?_⟩
  intro Q route
  obtain ⟨ok,count,incl,clear⟩ := post Q route
  exact p.first_open ok count incl clear

theorem Packed.for_sample (p : Packed x univ S (Fintype.card G) M F L w Λ k)
    (room : L/64 ≤ S.card) (sub : X ⊆ k.pop) (len : X.card = poolSize F L w) :
    ∃ r, ForSample h k X r := by
  obtain ⟨y,load⟩ := p.load (h:=h) room sub len
  have all (Q : Matching I G) (route : EarlyRoute y F L (startHoles F L) w Q) :
      ∃ z, Flight h k X y Q z ∧ z.Limits := by
    have ready := load.2.2 Q route
    obtain ⟨z,run⟩ := flight_exists (h:=h) p sub len load.1 ready
    exact ⟨z,run,(run.check ready).1⟩
  obtain ⟨r,continued⟩ := load.2.1.extend h.indexed all
  exact ⟨r,y,load,continued⟩

def attemptCap (n L w Λ : ℕ) := earlyPrice n L w + flightCap n L Λ

theorem ForSample.check (trial : ForSample h k X r) :
    ValidReport x r (attemptCap (Fintype.card G) L w Λ) (Long.Robust x X k.pop.card) := by
  obtain ⟨_,load,proceed⟩ := trial
  exact proceed.sound h.indexed (fun Q route _ task => task.check (load.2.2 Q route))

def UsingKit (h : Setup x S T w Λ L M F) (k : Kit I) (r : Report) :=
  ∃ (p : Packed x univ S (Fintype.card G) M F L w Λ k) (f : Finset I → Report),
    (∀ X, X ⊆ k.pop → X.card = poolSize F L w → ForSample h k X (f X)) ∧
    r = Report.mix (Long.samplePool k.pop (poolSize F L w) p.start).next f

theorem Packed.use (p : Packed x univ S (Fintype.card G) M F L w Λ k)
    (room : L/64 ≤ S.card) : ∃ r, UsingKit h k r := by
  classical
  let _ : Nonempty Report := ⟨Report.fixed 0 0⟩
  choose! f all using (fun X => p.for_sample (X:=X) (h:=h) room)
  exact ⟨_,p,f,all,rfl⟩

omit [DecidableEq G] [Fintype G] [DecidableEq I] [Fintype I] [Nonempty I] in
theorem pool_mix {A : Type*} {P good : A → Prop} {K : (A → ℝ) → ℝ} {a : A → Report}
    {b : ℝ} (law : Moment P 1 K) (all : ∀ i, P i → ValidReport x (a i) b (good i))
    (ok : K (fun i => Samples.flag (¬ good i)) ≤ 1/16) :
    ValidReport x (Report.mix K a) b False ∧ 1/4 ≤ (Report.mix K a).chance := by
  constructor
  · apply ValidReport.mix law
    intro i hi
    obtain ⟨lim,pay,lo,up,_,out⟩ := all i hi
    exact ⟨lim,pay,lo,up,False.elim,out⟩
  have cmp : K (fun _ => 1/2) ≤ K (fun i => (a i).chance + Samples.flag (¬ good i)) := by
    refine law.mono ?_
    intro i hi
    obtain ⟨_,_,lo,_,yes,_⟩ := all i hi
    by_cases h : good i
    · rw [Samples.flag_not (not_not.mpr h),add_zero]
      exact yes h
    · rw [Samples.flag_of h]
      linarith
  rw [law.constant,law.plus (fun i => (a i).chance) (fun i => Samples.flag (¬ good i))] at cmp
  change 1/4 ≤ K (fun i => (a i).chance)
  linarith only [cmp,ok]

theorem UsingKit.check (used : UsingKit h k r) :
    ValidReport x r (attemptCap (Fintype.card G) L w Λ) False ∧ 1/4 ≤ r.chance := by
  obtain ⟨p,f,all,rfl⟩ := used
  have inj := p.distinct.mono (by exact subset_union_left :
    ↑k.pop ⊆ (↑(k.pop ∪ k.last) : Set I))
  have small := Long.sample_failure p.start inj le_rfl h.size.big
    (by have := h.size.wp; omega) h.size.sample_floor
  exact pool_mix (x:=x) (a:=f) (Long.samplePool k.pop (poolSize F L w) p.start).moment
    (fun X hx => (all X hx.1 hx.2).check) small

def Solves (x : I → G) (r : Report) (b : ℝ) :=
  r.Limits ∧ r.chance = 1 ∧ r.pay ≤ b ∧ Witness x

theorem UsingKit.restart (used : UsingKit h k r) :
    Solves x r.retry (4 * attemptCap (Fintype.card G) L w Λ) := by
  obtain ⟨⟨lim,pay,_,hi,_,out⟩,lo⟩ := used.check
  have nn : 0 ≤ attemptCap (Fintype.card G) L w Λ := by
    unfold attemptCap flightCap finalCap
    positivity
  exact ⟨lim.retry lo hi,rfl,Report.retry_cost lo pay nn,out (by linarith)⟩

end ModularGame.Reserve
