import ModularGame.Template.Drift

/-!
# An adaptive sequence of at most D trials

The same pool and unused destinations persist until a pause. The
legal execution and work bounds do not require good preparation.
Only the drift inequality uses it.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M N : State G} {X B : Finset G}
  {t : ℕ} {l : Law (State G)}

def installFee (N : State G) : Law (State G) :=
  .spend (Fintype.card G) (by positivity) (.atom N)

inductive Trials (P : Problem G) (X : Finset G) :
    ℕ → State G → Law (State G) → Prop
  | none (M : State G) : Trials P X 0 M (.atom M)
  | done {M : State G} {t : ℕ} (small : M.error P.g ≤ P.L) : Trials P X t M (.atom M)
  | more {t : ℕ} {M : State G} {B : Finset G} {x : Words P M}
      {next : Seed P M → State G} {child : Seed P M → Law (State G)} (live : P.L < M.error P.g) (tar : Targets P M B)
      (stock : Stock M P.g X P.D x) (q : Ready P M X)
      (act : ∀ z, Act P M B X x z (next z))
      (yes : ∀ z, pause P M (next z) → child z = installFee (next z))
      (no : ∀ z, ¬pause P M (next z) → Trials P X t (next z) (child z)) :
      Trials P X (t+1) M
        (.spend P.inspect (by positivity) ((sample x (face_pos q live tar)).bind child))

theorem trials (q : Ready P M X) (t : ℕ) : ∃ l, Trials P X t M l := by
  induction t generalizing M with
  | zero => exact ⟨_,.none M⟩
  | succ t ih =>
    rcases le_or_gt (M.error P.g) P.L with dead|alive
    · exact ⟨_,.done dead⟩
    obtain ⟨B,hB⟩ := targets q.ok alive
    obtain ⟨x,hx⟩ := words q.ok alive q.held q.size
    choose next step using action hB hx
    have children (z : Seed P M) : ∃ c,
        (pause P M (next z) → c = installFee (next z)) ∧
        (¬pause P M (next z) → Trials P X t (next z) c) := by
      by_cases stop : pause P M (next z)
      · exact ⟨_,fun _ => rfl,fun h => (h stop).elim⟩
      obtain ⟨l,hl⟩ := ih (((step z).safe q alive hx).1.again stop).1
      exact ⟨l,fun h => (stop h).elim,fun _ => hl⟩
    choose child yes no using children
    exact ⟨_,.more alive hB hx q step yes no⟩

structure TrialEstimate (P : Problem G) (X : Finset G) (t : ℕ)
    (M : State G) (l : Law (State G)) : Prop where
  valid : ∀ N, l.reaches N → Within P N ∧ N.error P.g ≤ M.error P.g
  work : l.cost ≤ P.quote t
  earn : Prepared (unused M) X P.W → Earns P M t l

theorem Trials.estimate (q : Ready P M X) (time : t ≤ P.D) (run : Trials P X t M l) :
    TrialEstimate P X t M l := by
  induction run with
  | none M =>
    exact ⟨by rintro N (rfl : N=M); exact ⟨q.ok,le_rfl⟩,
      by simp [Law.cost],fun _ => by simp [Earns,Law.mean]⟩
  | @done M t small =>
    have zero : bal P M = 0 := by simp [bal,due,not_lt.mpr small]
    exact ⟨by rintro N (rfl : N=M); exact ⟨q.ok,le_rfl⟩,
      by simp [Law.cost],fun _ => by simp [Earns,Law.mean,zero]⟩
  | @more t M B x next child live tar stock ready act yes no ih =>
    have safe (z : Seed P M) := (act z).safe q live stock
    have recStep (z : Seed P M) (h : ¬pause P M (next z)) :=
      ih z h ((safe z).1.again h).1 (by omega)
    refine ⟨?_,?_,?_⟩
    · intro N hN
      rw [Law.reaches,Law.reaches_bind] at hN
      obtain ⟨z,_,mem⟩ := hN
      have u := (safe z).1
      by_cases stop : pause P M (next z)
      · rw [yes z stop,installFee,Law.reaches,Law.reaches] at mem
        exact mem.symm ▸ (show Within P (next z) ∧ (next z).error P.g ≤ M.error P.g from
          ⟨u.ok,u.mono⟩)
      obtain ⟨ok,le⟩ := (recStep z stop).valid N mem
      exact ⟨ok,le.trans u.mono⟩
    · have low (z : Seed P M) : (child z).cost ≤ P.quote t := by
        by_cases stop : pause P M (next z)
        · rw [yes z stop,installFee,Law.cost,Law.cost,add_zero]
          exact_mod_cast (Nat.le_add_left (Fintype.card G) (t*P.inspect))
        exact (recStep z stop).work
      rw [Law.cost,Law.cost_bind,sample_cost,zero_add]
      apply le_trans (add_le_add le_rfl (Law.upper _ fun z _ => low z))
      unfold Scales.quote
      push_cast
      exact le_of_eq (by ring)
    intro prep
    unfold Earns
    rw [Law.mean]
    apply combined (win:=prize P M B X x)
    · unfold Scales.factor
      push_cast
      exact chance q live tar stock prep
    intro z
    by_cases stop : pause P M (next z)
    · rw [yes z stop,installFee,Law.mean,Law.mean]
      exact stop_pay live time stop _
    obtain ⟨u,hit⟩ := safe z
    have good : Prepared (unused (next z)) X P.W := by rw [(u.again stop).2]; exact prep
    exact cont_pay q.ok live time u.mono hit ((recStep z stop).earn good)

end ModularGame.Template
