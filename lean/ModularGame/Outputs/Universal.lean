import ModularGame.Outputs.Main

/-!
# Every certified distribution of outputs

The paper supplies an algorithm and bounds every scalar process.
Here the quantifier ranges directly over the probability laws.
The proof first derives convergence of each report from the
constructors of the tree. The positive mass of some finite-cutoff
outcome then allows the scalar bound to be applied to this very
report. No favourite history or favourable law has to be chosen.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve Adaptive

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w T Λ : ℕ}
  {sub : Branch.{u}} {E : Answers I G} {r : Report} {paid : ℕ → ℝ}
  {P : Algorithm I G} {M : Machine I G} {B : ℝ}

def Ends (sub : Branch.{u}) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    ∀ {y : H → H} {a : Report} {U : Answers H H} {b : ℕ → ℝ},
      sub H y a U b → a.Limits ∧ a.chance = 1

theorem Node.ends [Nonempty I] (run : Node sub x T w Λ r E paid) (kids : Ends sub)
    (size : Fintype.card I = Fintype.card G) : r.Limits ∧ r.chance = 1 := by
  cases run with
  | fourth _ act => exact ⟨act.limits size,rfl⟩
  | heavy _ _ _ act =>
    exact ⟨⟨act.process.tends.1.const_add _,act.process.tends.2⟩,rfl⟩
  | short _ _ act =>
    obtain ⟨lim,one,_⟩ := act.run.check size
    exact ⟨lim.add _,one⟩
  | walk _ act =>
    obtain ⟨⟨cut,_,_,hi,_⟩,lo⟩ := act.used.check
    exact ⟨(cut.add _).retry lo hi,rfl⟩
  | subgroup _ d _ calls =>
    exact ⟨(family_limits (fun i => kids _ (calls i))).add _,rfl⟩

theorem ends (w Λ j : ℕ) : Ends (nested.{u} w Λ j) := by
  induction j with
  | zero =>
    intro H _ _ _ y a U b run
    exact False.elim run
  | succ j ih =>
    intro H _ _ _ y a U b run
    rw [nested] at run
    exact run.ends ih rfl

/-- The report, cutoff laws and costs are part of the input. -/
def Tracks (P : Algorithm I G) (M : Machine I G) :=
  ∀ {r E paid}, M r E paid →
    r.Limits ∧ r.chance = 1 ∧ Records (Emits P r) r E paid

theorem tracks_fifth (size : Fintype.card I = Fintype.card G) (x : I → G) (w Λ : ℕ) :
    Tracks (Fifth x w Λ) (fifthTree x w Λ) := by
  rintro ⟨c,p,cost,done⟩ E paid ⟨ne,run⟩
  let _ : Nonempty I := ne
  obtain ⟨lim,one⟩ := run.ends (ends w Λ (w-1)) size
  change p = 1 at one
  subst p
  exact ⟨lim,rfl,(run.check (linked w Λ (w-1)) size).weaken (fun _ hz => ⟨ne,hz⟩)⟩

theorem tracks_frequent (size : Fintype.card I = Fintype.card G) (x : I → G) (w : ℕ) :
    Tracks (Adaptive.Frequent x w) (frequentTree x w) := by
  intro r E paid run
  cases run with
  | @run H d E c cost done counts top inside act =>
    have lim : (Report.mk c 1 cost done).Limits := act.process.tends
    have law : Law (fun b => ∃ z, Hierarchy.Route H x w (Fintype.card G)
      (Hierarchy.start d) b.1 b.2 z) done E := act.law size
    refine ⟨lim.add _,rfl,?_⟩
    apply ((Records.basic law (Grows.settles (act.mono size) law) lim).add _).weaken
    rintro z ⟨_,path⟩
    exact Adaptive.Frequent.run counts top inside act.process path

theorem tracks_dense (size : Fintype.card I = Fintype.card G) (x : I → G) (w : ℕ) :
    Tracks (Adaptive.Dense x w) (denseTree x w) := by
  rintro ⟨c,p,cost,done⟩ E bill ⟨act,eq,one⟩
  change bill = cost at eq
  subst bill
  change p = 1 at one
  subst p
  have lim : (Report.mk c 1 cost done).Limits := act.process.tends size
  have law : Law (fun b => Support.Route x w (Matching.empty I G) b.1 b.2) done E :=
    act.law size
  exact ⟨lim,rfl,(Records.basic law (Grows.settles (act.mono size) law) lim).weaken
    (fun _ hz => ⟨act.process,hz⟩)⟩

theorem tracks_selected (size : Fintype.card I = Fintype.card G) (x : I → G) (w Λ : ℕ) :
    Tracks (select x w (rounded (Fintype.card G)) (Fifth x w Λ)) (selected x w Λ) := by
  simp only [selected,select]
  split
  · exact tracks_fifth size x w Λ
  split
  · exact tracks_frequent size x w
  exact tracks_dense size x w

/-- Every conclusion refers to the same numerical report, distribution
and price. It also provides a specific witness with positive probability. -/
def Accurate (x : I → G) (P : Algorithm I G) (B : ℝ)
    (r : Report) (E : Answers I G) (paid : ℕ → ℝ) :=
  r.Limits ∧ r.chance = 1 ∧ r.pay ≤ B ∧
  Records (Emits P r) r E paid ∧
  Finishes (fun z => Emits P r z ∧ ∀ i, x i = z.1 i + z.2 i) E paid B ∧
  ∃ (z : Pair I G) (t : ℕ),
    Emits P r z ∧ (∀ i, x i = z.1 i + z.2 i) ∧ 0 < mass (E t) z

omit [DecidableEq G] [Fintype G] [DecidableEq I] in
theorem Tracks.accurate (link : Tracks P M) (sound : Sound x P B) (run : M r E paid) :
    Accurate x P B r E paid := by
  obtain ⟨lim,one,record⟩ := link run
  have good := record.weaken (Q:=fun z => Emits P r z ∧ ∀ i, x i = z.1 i + z.2 i)
    (fun z hz => ⟨hz,(sound _ _ _ _ _ hz).1⟩)
  obtain ⟨z,⟨path,equations⟩,t,pos⟩ := (good.finishes lim one (le_refl r.pay)).exists
  have cap := (sound _ _ _ _ _ path).2.2.2
  exact ⟨lim,one,cap,record,good.finishes lim one cap,z,t,path,equations,pos⟩

/-- The uniform rate for every process admitted by the recursive grammar. -/
theorem every_fifth (size : Fintype.card I = Fintype.card G) (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    ∀ {r E paid}, fifthTree x w (w^200) r E paid →
      Accurate x (Fifth x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) r E paid := by
  intro n w r E paid run
  exact Tracks.accurate (tracks_fifth size x w (w^200)) (fifth_all x) run

/-- The input-dependent rate for every process in the selected branch. -/
theorem every_adaptive (size : Fintype.card I = Fintype.card G) (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    ∀ {r E paid}, selected x w (w^200) r E paid →
      Accurate x (select x w (rounded n) (Fifth x w (w^200)))
        (2*n*paperRate x*(w:ℝ)^5201) r E paid := by
  intro n w r E paid run
  exact Tracks.accurate (tracks_selected size x w (w^200)) (adaptive_all size x) run

end ModularGame.Outputs
