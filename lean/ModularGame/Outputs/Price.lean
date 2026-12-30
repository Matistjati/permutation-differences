import ModularGame.Outputs.Universal
import ModularGame.Outputs.EarlyPrice
import ModularGame.Outputs.LatePrice

/-!
# Nonnegativity and the numerical envelope at every cutoff

For the recursive branches, a reported probability is a lower bound,
and the reported cost is an upper bound. This proof includes the cost
of the distribution-dependent continuation on the returned tuple.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Support Outputs

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {F L R w : ℕ} {r : Report}
  {A : Matching I G → Report → Prop}

theorem Continue.price (run : Continue x F L R w A r) (size : Fintype.card I = Fintype.card G)
    (t : ℕ) (nn : ∀ M v, A M v → 0 ≤ v.cost t) : 0 ≤ r.cost t := by
  obtain ⟨c,cost,done,eval,cut,f,early,lim,act,rfl⟩ := run
  have law := (early.1.cut_law size (light_cap _ _) t).1
  exact add_nonneg (early.1.process.cost_nonneg size (light_cap _ _) t)
    (cut_nonnegative law (fun M hm => nn M (f M) (act M hm)))

theorem DirectRun.price (run : DirectRun x F L w r) (size : Fintype.card I = Fintype.card G)
    (t : ℕ) : 0 ≤ r.cost t := by
  apply Continue.price run size t
  rintro M v ⟨a,b,c,ok,rfl⟩
  exact Nat.cast_nonneg c

end ModularGame.Reserve

namespace ModularGame.Outputs
open Support Reserve Adaptive

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w T Λ L M F : ℕ}
  {S : Finset G} {h : Setup x S T w Λ L M F} {k : Kit I}
  {sub : Branch.{u}} {E : Answers I G} {r : Report} {paid : ℕ → ℝ}
  {c : ℝ} {cost done : ℕ → ℝ}

theorem Pool.price [Nonempty I] (run : Pool h k r E) (t : ℕ) : 0 ≤ r.cost t := by
  obtain ⟨pk,f,all,rfl⟩ := run.used
  apply cut_nonnegative (Long.samplePool k.pop (poolSize F L w) pk.start).moment
  intro X hx
  obtain ⟨y,_,early⟩ := all X hx.1 hx.2
  exact early.price h.indexed t (fun _ _ flight => flight.price t)

theorem Fourth.price (run : Fourth x L w c cost done E) (size : Fintype.card I = Fintype.card G)
    (t : ℕ) : 0 ≤ cost t := by
  cases run with
  | frequent _ _ act =>
    exact add_nonneg (Nat.cast_nonneg _) (act.process.cost_nonneg t)
  | light _ cap del _ =>
    have nn := weight_nonneg (del.cut_law size cap t).1
    exact add_nonneg (del.process.cost_nonneg size cap t) (mul_nonneg nn (Nat.cast_nonneg _))

/-- Lower bounds on both the completion estimate and the actual fee. -/
def PositiveBranch (sub : Branch.{u}) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    ∀ {y : H → H} {a : Report} {U : Answers H H} {b : ℕ → ℝ},
      sub H y a U b → ∀ t, 0 ≤ a.done t ∧ 0 ≤ b t

theorem Node.nonneg [Nonempty I] {child : Child.{u}}
    (run : Node sub x T w Λ r E paid) (size : Fintype.card I = Fintype.card G)
    (link : Linked child sub) (kids : PositiveBranch sub) (t : ℕ) :
    0 ≤ r.done t ∧ 0 ≤ paid t := by
  cases run with
  | fourth _ act =>
    exact ⟨weight_nonneg ((act.check size).1 t).1,act.price size t⟩
  | heavy _ _ _ act =>
    exact ⟨weight_nonneg (act.law size t).1,
      add_nonneg (Nat.cast_nonneg _) (act.process.cost_nonneg t)⟩
  | short _ _ act =>
    exact ⟨weight_nonneg ((act.check size).1 t).1,
      add_nonneg (init_nonneg _ _ _) (act.run.price size t)⟩
  | walk _ act =>
    exact ⟨weight_nonneg (act.restarted.1 t).1,
      Samples.restart_nonneg (act.check.1 t).2
        (add_nonneg (init_nonneg _ _ _) (act.price t)) t⟩
  | subgroup _ d post calls =>
    have branch := fun i => link _ (calls i)
    exact ⟨le_max_left _ _,add_nonneg (init_nonneg _ _ _)
      (post.price branch (fun _ _ hz => hz.2) t (fun i => (kids _ (calls i) t).2))⟩

theorem positive_branch (w Λ j : ℕ) : PositiveBranch (nested.{u} w Λ j) := by
  induction j with
  | zero =>
    intro H _ _ _ y a U b run
    exact False.elim run
  | succ j ih =>
    intro H _ _ _ y a U b run
    rw [nested] at run
    exact run.nonneg rfl (linked w Λ j) ih

def Priced (M : Machine I G) :=
  ∀ {r E paid}, M r E paid → ∀ t, 0 ≤ r.done t ∧ 0 ≤ paid t

theorem priced_fifth (size : Fintype.card I = Fintype.card G) (x : I → G) (w Λ : ℕ) :
    Priced (fifthTree x w Λ) := by
  rintro r E paid ⟨ne,run⟩
  let _ : Nonempty I := ne
  exact run.nonneg size (linked w Λ (w-1)) (positive_branch w Λ (w-1))

theorem priced_frequent (size : Fintype.card I = Fintype.card G) (x : I → G) (w : ℕ) :
    Priced (frequentTree x w) := by
  intro r E paid run t
  cases run with
  | run _ _ _ act =>
    exact ⟨weight_nonneg (act.law size t).1,
      add_nonneg (Nat.cast_nonneg _) (act.process.cost_nonneg t)⟩

theorem priced_dense (size : Fintype.card I = Fintype.card G) (x : I → G) (w : ℕ) :
    Priced (denseTree x w) := by
  rintro r E paid ⟨act,rfl,_⟩ t
  exact ⟨weight_nonneg (act.law size t).1,act.process.cost_nonneg size t⟩

theorem priced_selected (size : Fintype.card I = Fintype.card G) (x : I → G) (w Λ : ℕ) :
    Priced (selected x w Λ) := by
  simp only [selected]
  split
  · exact priced_fifth size x w Λ
  split
  · exact priced_frequent size x w
  exact priced_dense size x w

/-- The probability and mean work at every cutoff, and the limit
of the mean work compared with the limiting upper bound. -/
def Envelope (r : Report) (E : Answers I G) (paid : ℕ → ℝ) :=
  (∀ t, 0 ≤ r.done t ∧ r.done t ≤ E t (fun _ => 1) ∧ E t (fun _ => 1) ≤ 1 ∧
    0 ≤ paid t ∧ paid t ≤ r.cost t) ∧
  ∃ c, Tendsto paid atTop (nhds c) ∧ 0 ≤ c ∧ c ≤ r.pay

omit [AddCommGroup G] [DecidableEq G] [Fintype G] [DecidableEq I] [Fintype I] in
theorem envelope {M : Machine I G} {P : Algorithm I G}
    (link : Tracks P M) (price : Priced M) (run : M r E paid) :
    Envelope r E paid := by
  obtain ⟨lim,_,record⟩ := link run
  obtain ⟨q,law,below⟩ := record.distribution
  obtain ⟨c,work⟩ := record.tends
  have pos := price run
  refine ⟨?_,c,work,ge_of_tendsto' work (fun t => (pos t).2),
    le_of_tendsto_of_tendsto' work lim.1 record.bounded⟩
  intro t
  rw [(law t).1.constant,mul_one]
  exact ⟨(pos t).1,below t,(law t).2,(pos t).2,record.bounded t⟩

theorem fifth_envelope (size : Fintype.card I = Fintype.card G) (x : I → G) (w Λ : ℕ)
    (run : fifthTree x w Λ r E paid) : Envelope r E paid :=
  envelope (tracks_fifth size x w Λ) (priced_fifth size x w Λ) run

theorem selected_envelope (size : Fintype.card I = Fintype.card G) (x : I → G) (w Λ : ℕ)
    (run : selected x w Λ r E paid) : Envelope r E paid :=
  envelope (tracks_selected size x w Λ) (priced_selected size x w Λ) run

end ModularGame.Outputs
