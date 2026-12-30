import ModularGame.Reserve.Flight

/-!
# Using the random output of the partial assignment

After the first phase the law, the costs and even the probability of
successful continuation can depend on the whole matching. Cost is
charged independently of success. All continuation bounds hold for
every matching in the first phase's support.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Matching Support

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {y x : I → G} {w F L R : ℕ}
  {c b : ℝ} {cost done : ℕ → ℝ} {good : Prop} {r : Report}
  {eval : (Matching I G → ℝ) → ℝ} {cut : (Matching I G → ℝ) → ℕ → ℝ}
  {f : Matching I G → Report}

def follow (c : ℝ) (cost : ℕ → ℝ) (eval : (Matching I G → ℝ) → ℝ)
    (cut : (Matching I G → ℝ) → ℕ → ℝ) (f : Matching I G → Report) : Report :=
  ⟨c+eval (fun Q => (f Q).pay),eval (fun Q => (f Q).chance),
   fun t => cost t + cut (fun Q => (f Q).cost t) t,
   fun t => cut (fun Q => (f Q).done t) t⟩

omit [DecidableEq G] [Fintype G] [DecidableEq I] [Fintype I] in
theorem ValidReport.mix {A : Type*} {P : A → Prop} {K : (A → ℝ) → ℝ} {a : A → Report}
    (law : Moment P 1 K) (all : ∀ i, P i → ValidReport x (a i) b good) :
    ValidReport x (Report.mix K a) b good := by
  have limits := Report.mix_limits law (f:=a) (fun i hi => (all i hi).1)
  have pay := Report.mix_cost law (f:=a) (fun i hi => (all i hi).2.1)
  have range := fun i hi => (all i hi).2.2
  have le : K (fun _ => 0) ≤ K (fun i => (a i).chance) :=
    law.mono (fun i hi => (range i hi).1)
  have hi : K (fun i => (a i).chance) ≤ K (fun _ => 1) :=
    law.mono (fun i hi => (range i hi).2.1)
  rw [law.constant,one_mul] at le hi
  refine ⟨limits,pay.trans_eq (one_mul _),le,hi,fun hg => ?_,fun pos => ?_⟩
  · have cmp : K (fun _ => 1/2) ≤ K (fun i => (a i).chance) :=
      law.mono (fun i h => (range i h).2.2.1 hg)
    rw [law.constant,one_mul] at cmp
    exact cmp
  · by_contra neg
    have cmp : K (fun i => (a i).chance) ≤ K (fun _ => 0) :=
      law.mono (fun i hi => le_of_not_gt fun h => neg ((range i hi).2.2.2 h))
    rw [law.constant,one_mul] at cmp
    exact pos.not_ge cmp

theorem Started.followed (start : Started y F L R w c cost done eval cut)
    (size : Fintype.card I = Fintype.card G)
    (lim : ∀ Q, (f Q).Limits)
    (all : ∀ Q, EarlyRoute y F L R w Q → ValidReport x (f Q) b good) :
    ValidReport x (follow c cost eval cut f) (earlyPrice (Fintype.card G) L w+b) good := by
  obtain ⟨process,charge,limit,_,law,_⟩ := start
  obtain ⟨_,cap,range⟩ := ValidReport.mix law all
  have work := process.varies size (light_cap _ _)
    (u:=fun t Q => (f Q).cost t) (v:=fun Q => (f Q).pay) (fun Q => (lim Q).1)
  have last := process.varies size (light_cap _ _)
    (u:=fun t Q => (f Q).done t) (v:=fun Q => (f Q).chance) (fun Q => (lim Q).2)
  exact ⟨⟨limit.add work,last⟩,add_le_add charge cap,range⟩

def Continue (y : I → G) (F L R w : ℕ) (next : Matching I G → Report → Prop)
    (r : Report) :=
  ∃ c cost done eval cut f, Started y F L R w c cost done eval cut ∧
    (∀ Q, (f Q).Limits) ∧ (∀ Q, EarlyRoute y F L R w Q → next Q (f Q)) ∧
    r = follow c cost eval cut f

variable {next : Matching I G → Report → Prop}

theorem Early.extend (start : Early y F L R w) (size : Fintype.card I = Fintype.card G)
    (full : ∀ Q, EarlyRoute y F L R w Q → ∃ z, next Q z ∧ z.Limits) :
    ∃ r, Continue y F L R w next r := by
  classical
  obtain ⟨c,cost,done,eval,cut,init⟩ := start.start size
  have choice (Q : Matching I G) : ∃ z : Report, z.Limits ∧ (EarlyRoute y F L R w Q → next Q z) := by
    by_cases ok : EarlyRoute y F L R w Q
    · obtain ⟨z,law,lim⟩ := full Q ok
      exact ⟨z,lim,fun _ => law⟩
    exact ⟨_,Report.fixed_limits 0 0,fun h => (ok h).elim⟩
  choose f rule using choice
  exact ⟨_,c,cost,done,eval,cut,f,init,fun Q => (rule Q).1,fun Q => (rule Q).2,rfl⟩

theorem Continue.sound (step : Continue y F L R w next r)
    (size : Fintype.card I = Fintype.card G)
    (full : ∀ Q, EarlyRoute y F L R w Q → ∀ z, next Q z → ValidReport x z b good) :
    ValidReport x r (earlyPrice (Fintype.card G) L w+b) good := by
  obtain ⟨_,_,_,_,_,_,start,lim,later,rfl⟩ := step
  exact start.followed size lim (fun Q route => full Q route _ (later Q route))

end ModularGame.Reserve
