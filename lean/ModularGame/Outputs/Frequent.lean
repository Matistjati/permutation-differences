import ModularGame.Hierarchy.Trace
import ModularGame.Outputs.Repeat

/-!
# Returned witnesses of the frequent-value process

Each finite cutoff uses the same successful atom, successor and
continuation for the charge, completion indicator and returned
pair. A failed trial stays at its current state. At a successful
draw the child process starts with its full own allowance.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : State G} {L D h : ℕ} {P : Profile G L} {x : I → G}
  {c : ℝ} {cost done : ℕ → ℝ} {E : ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}

inductive Emits (P : Profile G L) (x : I → G) (h : ℕ) :
    ℕ → State G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) →
      (ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ) → Prop
  | finish {D : ℕ} {M : State G} {a b : I ≃ G} {z : ℕ}
      (clean : M.error (P.allow D) = 0) (last : D ≤ L)
      (solved : Finish M L x a b z) :
      Emits P x h D M z (fun _ => z) (fun _ => 1) (fun _ f => f (a,b))
  | restart {D : ℕ} {M : State G} {c : ℝ} {cost done : ℕ → ℝ}
      {E : ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}
      (clean : M.error (P.allow D) = 0) (large : L < D)
      (child : Emits P x h (halve D) M c cost done E) :
      Emits P x h D M (↑(Fintype.card G*h:ℕ)+c)
        (fun t => ↑(Fintype.card G*h:ℕ)+cost t) done E
  | trial {D : ℕ} {M : State G} {q : Draw G} {c : Atom G → ℝ}
      {cost done : Atom G → ℕ → ℝ}
      {E : Atom G → ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}
      (active : 0 < M.error (P.allow D))
      (rule : Rule P D M q) (nonempty : 0 < q.den)
      (success : 0 < (q.good M (P.allow D)).card)
      (stable : ∀ a ∈ q.flat, a ∉ q.good M (P.allow D) → q.next a.1 = M)
      (children : ∀ a ∈ q.good M (P.allow D),
        Emits P x h D (q.next a.1) (c a) (cost a) (done a) (E a)) :
      Emits P x h D M
        (Retry.mean q.flat (q.good M (P.allow D)) q.fee c)
        (fun t => q.retry M (P.allow D) (fun a => cost a t) t)
        (fun t => Retry.truncate q.flat (q.good M (P.allow D)) 0 (fun a => done a t) t)
        (fun t f => Retry.truncate q.flat (q.good M (P.allow D)) 0 (fun a => E a t f) t)

theorem Process.emits (run : Process P x h D M c cost done) :
    ∃ E, Emits P x h D M c cost done E := by
  induction run with
  | finish clean last solved => exact ⟨_,.finish clean last solved⟩
  | restart clean large _ ih =>
    obtain ⟨E,child⟩ := ih
    exact ⟨_,.restart clean large child⟩
  | trial active rule pos success stable _ ih =>
    choose! E children using ih
    exact ⟨_,.trial active rule pos success stable children⟩

theorem Emits.process (u : Emits P x h D M c cost done E) :
    Process P x h D M c cost done := by
  induction u with
  | finish clean last solved => exact .finish clean last solved
  | restart clean large _ ih => exact .restart clean large ih
  | trial active rule pos success stable _ ih => exact .trial active rule pos success stable ih

/-- Hierarchy output laws are valid even without a separate size
assumption, as each leaf already supplies equivalences. -/
theorem Emits.at_cutoff (u : Emits P x h D M c cost done E) (t : ℕ) :
    Support.Moment (fun z => ∃ k, Route P x h D M z.1 z.2 k) (done t) (E t) ∧ done t ≤ 1 := by
  induction u with
  | finish clean last solved =>
    exact ⟨Support.Moment.point ⟨_,.finish clean last solved⟩,le_rfl⟩
  | restart clean large _ ih =>
    refine ⟨ih.1.weaken ?_,ih.2⟩
    rintro z ⟨k,child⟩
    exact ⟨_,.restart clean large child⟩
  | @trial D M q c cost done E active rule _ success _ _ ih =>
    apply Outputs.truncated (q.sub _ _) success (d:=fun a => done a t) (E:=fun a => E a t)
    intro a ha
    refine ⟨(ih a ha).1.weaken ?_,(ih a ha).2⟩
    rintro z ⟨k,child⟩
    exact ⟨_,.trial active rule a (q.sub _ _ ha) child⟩

theorem Emits.law (u : Emits P x h D M c cost done E)
    (_size : Fintype.card I = Fintype.card G) (t : ℕ) :
    Support.Moment (fun z => ∃ k, Route P x h D M z.1 z.2 k) (done t) (E t) ∧ done t ≤ 1 :=
  u.at_cutoff t

theorem Emits.mono (u : Emits P x h D M c cost done E)
    (size : Fintype.card I = Fintype.card G)
    (f : ((I ≃ G) × (I ≃ G)) → ℝ) (nn : ∀ z, 0 ≤ f z) :
    Monotone (fun t => E t f) := by
  induction u with
  | finish => exact monotone_const
  | restart _ _ _ ih => exact ih
  | @trial D M q c cost done E _ _ _ success _ children ih =>
    exact Outputs.truncated_mono (q.sub _ _) success (fun a t => E a t f)
      (fun a ha t => Reserve.cut_nonnegative ((children a ha).law size t).1 (fun _ _ => nn _)) ih

end ModularGame.Hierarchy
