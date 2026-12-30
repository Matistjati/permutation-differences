import ModularGame.Support.Main
import ModularGame.Outputs.Repeat

/-!
# Returned witnesses of the dense-support process

The initial choices average over ordered pairs of distinct holes.
A dense stage composes the actual accepted law with the child
kernels. A timeout contributes zero for every output test.
-/
open Finset
noncomputable section
namespace ModularGame.Support
open Matching

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {w : ℕ}
  {c : ℝ} {cost done : ℕ → ℝ} {E : ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}

inductive Emits (x : I → G) (w : ℕ) :
    Matching I G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) →
      (ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ) → Prop
  | finish {M : Matching I G} {a b : I ≃ G} {z : ℕ}
      (last : Last (Fintype.card G) M.holes.card (support x) w)
      (complete : Finished M x a b z) :
      Emits x w M z (fun _ => z) (fun _ => 1) (fun _ f => f (a,b))
  | first {M : Matching I G} {i : I} {c : G×G → ℝ} {cost done : G×G → ℕ → ℝ}
      {E : G×G → ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}
      (early : Early (Fintype.card G) M.holes.card (support x) w)
      (two : 1 < M.holes.card) (fresh : i ∉ M.used)
      (children : ∀ j ∈ M.holes.offDiag,
        Emits x w (M.draw x i j) (c j) (cost j) (done j) (E j)) :
      Emits x w M
        ((∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + c j))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, ((M.toll x i j:ℝ) + cost j t))/M.holes.offDiag.card)
        (fun t => (∑ j ∈ M.holes.offDiag, done j t)/M.holes.offDiag.card)
        (fun t f => (∑ j ∈ M.holes.offDiag, E j t f)/M.holes.offDiag.card)
  | trial {M : Matching I G} {p b : ℝ} {K : (Matching I G → ℝ) → ℝ}
      {c : Matching I G → ℝ} {cost done : Matching I G → ℕ → ℝ}
      {E : Matching I G → ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}
      (range : Dense (Fintype.card G) M.holes.card (support x) w)
      (stage : Stage x M w p b K)
      (children : ∀ N, Progress x M.holes.card w N →
        Emits x w N (c N) (cost N) (done N) (E N)) :
      Emits x w M ((b+K c)/p)
        (fun t => Samples.restart p (b + K (fun N => cost N t)) t)
        (fun t => Samples.restart p (K (fun N => done N t)) t)
        (fun t f => Samples.restart p (K (fun N => E N t f)) t)

theorem Process.emits (run : Process x w M c cost done) :
    ∃ E, Emits x w M c cost done E := by
  induction run with
  | finish last complete => exact ⟨_,.finish last complete⟩
  | first early two fresh _ ih =>
    choose! E children using ih
    exact ⟨_,.first early two fresh children⟩
  | trial range stage _ ih =>
    choose! E children using ih
    exact ⟨_,.trial range stage children⟩

theorem Emits.process (u : Emits x w M c cost done E) :
    Process x w M c cost done := by
  induction u with
  | finish last complete => exact .finish last complete
  | first early two fresh _ ih => exact .first early two fresh ih
  | trial range stage _ ih => exact .trial range stage ih

theorem Emits.law (u : Emits x w M c cost done E)
    (size : Fintype.card I = Fintype.card G) (t : ℕ) :
    Moment (fun z => Route x w M z.1 z.2) (done t) (E t) ∧ done t ≤ 1 := by
  have := finite_matching I G
  induction u with
  | finish last solved => exact ⟨Moment.point (.finish last solved),le_rfl⟩
  | @first M i c cost done E early two fresh _ ih =>
    apply Outputs.averaged (pair_count_pos two) (d:=fun j => done j t) (E:=fun j => E j t)
    intro j hj
    exact ⟨(ih j hj).1.weaken (fun _ h => .first early fresh hj h),(ih j hj).2⟩
  | @trial M p b K c cost done E range stage _ ih =>
    have rule := stage.contract size range
    have cap := Reserve.cut_upper rule.rule (fun N h => (ih N h).2)
    refine Reserve.cut_restart rule.upper ?_ cap t
    apply Reserve.cut_compose (Reserve.restrict_positive rule.rule) (d:=fun N => done N t)
      (f:=fun N => E N t)
    intro N h
    exact (ih N h.1).1.weaken (fun _ sub => .trial range stage h.2 sub)

theorem Emits.mono (u : Emits x w M c cost done E)
    (size : Fintype.card I = Fintype.card G)
    (f : ((I ≃ G) × (I ≃ G)) → ℝ) (nn : ∀ z, 0 ≤ f z) :
    Monotone (fun t => E t f) := by
  induction u with
  | finish => exact monotone_const
  | first _ two _ _ ih =>
    exact fun _ _ tu => div_le_div_of_nonneg_right (sum_le_sum
      (fun j hj => ih j hj tu)) (pair_count_pos two).le
  | @trial M p b K c cost done E range stage children ih =>
    have r := stage.contract size range
    apply Reserve.cut_restart_mono r.upper (u:=fun t => K (fun N => E N t f))
    · intro t
      exact Reserve.cut_nonnegative r.rule (fun N h =>
        Reserve.cut_nonnegative ((children N h).law size t).1 (fun _ _ => nn _))
    exact fun _ _ tu => r.rule.mono (fun N h => ih N h tu)

end ModularGame.Support
