import ModularGame.Operational.Partial.Capped

/-!
# An inner timeout stops the entire trial

A successful batch passes its result to a continuation. A completed
acquisition with an inadequate batch triggers an outer retry.
An unfinished acquisition contributes failure and incurs its own
cost, with no further trial in that execution.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Samples Scale Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d w Q R : ℕ} {eval : Law I G} {c : ℝ} {cost : ℕ → ℝ} {sample : Tests I G}

def passed (sample : Tests I G) (R : ℕ) (policy : ∀ T, Policy x T Q (time w)) (t : ℕ)
    (u : Matching I G → ℝ) :=
  sample (fun N T => phase N R (policy T) u) t

def stop (sample : Tests I G) (R : ℕ) (policy : ∀ T, Policy x T Q (time w)) (t : ℕ) :=
  1 - sample (fun _ _ => 1) t + sample (rate x w Q R policy) t

def bill (x : I → G) (w Q : ℕ) (sample : Tests I G) (cost : ℕ → ℝ) (t : ℕ) :=
  cost t + sample (work x w Q) t

theorem attempt_law (run : Truncated x Z m M X d eval c sample cost) (mp : 0 < m)
    (R : ℕ) (policy : ∀ T, Policy x T Q (time w)) (t : ℕ) :
    Moment (Reached x m w Q R) (sample (rate x w Q R policy) t) (passed sample R policy t) ∧
      sample (rate x w Q R policy) t ≤ stop sample R policy t ∧ stop sample R policy t ≤ 1 := by
  obtain ⟨law,upper⟩ := run.law t
  refine ⟨?_,?_,?_⟩
  · apply Reserve.cut_compose law
      (d:=fun z => mass z.1 R (policy z.2)) (f:=fun z => phase z.1 R (policy z.2))
    rintro ⟨N,T⟩ ⟨held,_⟩
    have h := phase_law held.ok R (policy T)
    rwa [held.holes] at h
  · exact le_add_of_nonneg_left (sub_nonneg.mpr upper)
  have bound : sample (rate x w Q R policy) t ≤ sample (fun _ _ => 1) t := by
    refine Reserve.cut_upper law (u:=fun z => mass z.1 R (policy z.2)) ?_
    rintro ⟨N,T⟩ ⟨held,_⟩
    exact mass_upper held.ok (by rw [held.holes]; exact mp) R (policy T)
  unfold stop
  linarith

theorem capped_law (run : Truncated x Z m M X d eval c sample cost) (mp : 0 < m)
    (R : ℕ) (policy : ∀ T, Policy x T Q (time w)) (t : ℕ) :
    let a := stop sample R policy t
    let p := sample (rate x w Q R policy) t
    Moment (Reached x m w Q R) (restart a p t) (fun u => restart a (passed sample R policy t u) t)
      ∧ restart a p t ≤ 1 := by
  obtain ⟨law,le,hi⟩ := attempt_law run mp R policy t
  exact Reserve.cut_restart hi law le t

theorem passed_limit (run : Truncated x Z m M X d eval c sample cost)
    (policy : ∀ T, Policy x T Q (time w))
    {u : ℕ → Matching I G → ℝ} {v : Matching I G → ℝ}
    (lim : ∀ N, Reached x m w Q R N → Tendsto (fun t => u t N) atTop (nhds (v N))) :
    Tendsto (fun t => passed sample R policy t (u t)) atTop (nhds (output x w Q R policy eval v)) := by
  refine run.varies (u:=fun t N T => phase N R (policy T) (u t))
    (v:=fun N T => phase N R (policy T) v) ?_
  intro N T held _
  have law := phase_law held.ok R (policy T)
  rw [held.holes] at law
  exact law.tends lim

end ModularGame.Operational.Early
