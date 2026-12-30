import ModularGame.Cutoff.Main

/-!
# Increasing output masses before restarting a sampled attempt

Every completed history of these components persists at a larger
cutoff. In particular every nonnegative output test has increasing
expectation. The outer restart of an attempt is a separate operation.
-/
open Finset
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

section
variable {A B : Type*} {P : A → Prop} {R : B → Prop} {a : Run A}
  {f : A → Run B} {E : Kernel A} {d : ℕ → ℝ} {μ : (A → ℝ) → ℝ} {p : ℝ}

private theorem own_mass (law : Outputs.Law P d E) (pay : ℕ → ℝ) :
    Outputs.Law P (Run.mk E pay).done E := by
  rw [done_eq law]
  exact law

private theorem fixed_growth (law : Moment P p μ) (hi : p ≤ 1) (c : ℝ) :
    Outputs.Law P (fixed μ c).done (fixed μ c).out ∧ Grows (fixed μ c).out :=
  ⟨own_mass (fixed_law law hi) (fun _ => c),Grows.fixed μ⟩

private theorem point_growth {x : A} (valid : P x) (c : ℝ) :
    Outputs.Law P (point x c).done (point x c).out ∧ Grows (point x c).out :=
  fixed_growth (Moment.point valid) le_rfl c

private theorem bind_growth (before : Outputs.Law P a.done a.out ∧ Grows a.out)
    (after : ∀ i, P i → Outputs.Law R (f i).done (f i).out ∧ Grows (f i).out) :
    Outputs.Law R (a.bind f).done (a.bind f).out ∧ Grows (a.bind f).out :=
  bind_grows before.1 before.2 (r:=fun i => (f i).done) (F:=fun i => (f i).out) after

end

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Z : Finset I} {S : Finset G}
  {T w Λ L M F R : ℕ} {h : Setup x S T w Λ L M F} {a : Run (Pair I G)}

theorem Acquired.growing {Q : Matching I G} {b : Run (Matching I G)}
    (run : Acquired x Z w F L R Q b)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) :
    Outputs.Law (Partial.Route x Z w F L R Q) b.done b.out ∧ Grows b.out := by
  obtain ⟨c,pay,ready,eval,cut,act,rfl⟩ := run
  have law : Outputs.Law (Partial.Route x Z w F L R Q) ready (fun t u => cut u t) :=
    act.law size cap
  exact ⟨own_mass law pay,fun _ nn => act.monotone size cap nn⟩

theorem Corrected.growing {Q : Matching (I ⊕ I) G}
    (run : Corrected h y Q a) : Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  obtain ⟨r,E,J,act,rfl⟩ := run
  exact ⟨own_mass (act.law.weaken _ (fun _ hz => hz.sum)) J.cost,act.grows⟩

theorem Assembled.growing {K : AddSubgroup G} [Fintype K] {d : Family h K}
    {z : Family.Returns K} (run : Assembled d z a) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,act,rfl⟩ := run
  exact act.growing

theorem Short.growing (run : Short x F L w a) (size : Fintype.card I = Fintype.card G) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  obtain ⟨first,reply,fee,step,finish,rfl⟩ := run
  apply bind_growth (step.growing size (light_cap _ _))
  intro Q route
  exact point_growth (P:=Sums x) (x:=reply Q) (finish Q route).1 (fee Q)

theorem Small.growing (run : Small x L w a) (size : Fintype.card I = Fintype.card G) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  cases run with
  | frequent _ _ act => exact ⟨(Cutoff.frequent act size).left,act.mono size⟩
  | @light Z first finish _ cap delivery complete =>
    apply bind_growth (delivery.growing size cap)
    intro Q route
    exact point_growth (P:=Sums x) (x:=finish Q) (complete Q route).choose_spec.1.1
      (Expected.allowance (Fintype.card G) L)

theorem Saturated.growing (run : Saturated x w a) (size : Fintype.card I = Fintype.card G) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  obtain ⟨_,_,_,_,pay,ready,E,act,rfl⟩ := run
  have law : Outputs.Law (Sums x) ready E := by
    intro t
    obtain ⟨ok,le⟩ := act.law size t
    exact ⟨ok.weaken (fun _ h => h.result),le⟩
  exact ⟨own_mass law pay,fun _ nn => act.monotone size nn⟩

theorem Popular.growing (run : Popular x w a) (size : Fintype.card I = Fintype.card G) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  obtain ⟨E,pay⟩ := a
  obtain ⟨r,act⟩ := run
  cases act with
  | run _ _ _ emits => exact ⟨(Cutoff.frequent emits size).left,emits.mono size⟩

variable [Nonempty I] {k : Kit I} {X : Finset I}

theorem Flew.growing {Q : Matching I G} (run : Flew h k X y Q a) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  let _ := finite_matching (I ⊕ I) G
  obtain ⟨p,c,K,g,term,post,rfl⟩ := run
  exact bind_growth (fixed_growth term.law term.charged.run.bounds.2.1 c)
    (f:=g) (fun u hu => (post u hu).growing)

theorem WithPool.growing (run : WithPool h k X a) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  obtain ⟨y,first,g,_,step,post,rfl⟩ := run
  exact bind_growth (step.growing h.indexed (light_cap _ _))
    (f:=g) (fun Q path => (post Q path).growing)

theorem Tried.growing (run : Tried h k a) :
    Outputs.Law (Sums x) a.done a.out ∧ Grows a.out := by
  obtain ⟨pk,g,all,rfl⟩ := run
  let D := Long.samplePool k.pop (poolSize F L w) pk.start
  exact bind_growth (fixed_growth D.moment le_rfl 0)
    (f:=g) (fun X h => (all X h.1 h.2).growing)

end ModularGame.Cutoff
