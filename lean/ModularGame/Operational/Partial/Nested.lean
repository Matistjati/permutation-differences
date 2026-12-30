import ModularGame.Operational.Partial.Common

/-!
# Statewise price under a single cutoff for both retry loops
-/
open Finset Filter
noncomputable section
namespace ModularGame.Operational.Early
open Samples Scale Support

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m w Q R d F : ℕ} {a : Law I G} {c : ℝ}
variable [Fintype I]

theorem nested_retry (run : Acquisition x Z m M d a c)
    (size : Fintype.card I = Fintype.card G)
    (range : Range (Fintype.card G) m d w 5 Q)
    (cap : ∀ v, freq Z x v ≤ F) (many : Q*F ≤ 1*Z.card) (pop : 0 < Z.card)
    (le : R ≤ m) (policy : ∀ T, Policy x T Q (time w)) :
    let p := a (rate x w Q R policy)
    let b := c + a (work x w Q)
    b/p * Z.card ≤ 304*(Fintype.card G:ℝ)^2*w ∧
    ∃ sample cost, Truncated x Z m M ∅ d a c sample cost ∧
      let s := stop sample R policy
      let ready := sample (rate x w Q R policy)
      let done := fun t => restart (s t) (ready t) t
      let paid := fun t => restart (s t) (bill x w Q sample cost t) t
      let E := fun t u => restart (s t) (passed sample R policy t u) t
      (∀ t, Moment (Reached x m w Q R) (done t) (E t) ∧ done t ≤ 1) ∧
      Tendsto paid atTop (nhds (b/p)) ∧ Tendsto done atTop (nhds 1) ∧
      ∀ u, Tendsto (fun t => E t u) atTop (nhds (output x w Q R policy a u / p)) := by
  intro p b
  obtain ⟨low,_,price⟩ := retry run size range cap many pop le policy
  obtain ⟨sample,cost,tr⟩ := run.tree.truncated
  refine ⟨price,sample,cost,tr,?_⟩
  intro s ready done paid E
  have hp : 0 < p := (by norm_num : (0:ℝ) < 1/8).trans_le low
  have stop_bound (t : ℕ) : s t ≤ 1 := (attempt_law tr range.mp R policy t).2.2
  have sl : Tendsto s atTop (nhds p) := stop_limit run.tree tr R policy
  refine ⟨capped_law tr range.mp R policy,?_,?_,?_⟩
  · exact limit_retry low stop_bound sl (tr.tends.2.add (tr.tends.1 (work x w Q)))
  · have completion : Tendsto ready atTop (nhds p) := tr.tends.1 _
    exact (div_self hp.ne') ▸ (show Tendsto done atTop (nhds (p/p)) from
      limit_retry low stop_bound sl completion)
  intro u
  exact common_limit run.tree tr range.mp policy low (u:=fun _ => u)
    (v:=u) (fun _ _ => tendsto_const_nhds)

end ModularGame.Operational.Early
