import ModularGame.Template.Exchange

/-!
# Repeating the simple exchanges costs at most 8n in expectation
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {X : Finset G}
  {l : Law (Pair G)} {t : ℕ}

inductive Fill (P : Problem G) : ℕ → State G → Finset G → Law (Pair G) → Prop
  | done (M : State G) (X : Finset G) : Fill P 0 M X (.atom (M,X))
  | more {t : ℕ} {M : State G} {X : Finset G} (q : Request P M X) {k : Pair G → Law (Pair G)}
      (tail : ∀ u, q.run.reaches u → Fill P t u.1 u.2 (k u)) : Fill P (t+1) M X (q.run.bind k)

theorem fill (ok : Within P M) (held : Held P M X) (size : X.card + t = P.p) :
    ∃ l, Fill P t M X l := by
  induction t generalizing M X with
  | zero => exact ⟨_,.done _ _⟩
  | succ t ih =>
    obtain ⟨q⟩ := request ok (by omega : X.card < P.p) held
    have children (u : Pair G) : ∃ k, q.run.reaches u → Fill P t u.1 u.2 k := by
      by_cases h : q.run.reaches u
      · obtain ⟨good,hld,count,_⟩ := q.valid ok held u h
        obtain ⟨k,hk⟩ := ih good hld (by omega)
        exact ⟨k,fun _ => hk⟩
      exact ⟨.atom u,fun hu => (h hu).elim⟩
    choose k tail using children
    exact ⟨_,.more q tail⟩

theorem Fill.bound (ok : Within P M) (held : Held P M X) (size : X.card + t = P.p)
    (f : Fill P t M X l) :
    (∀ u, l.reaches u → Ready P u.1 u.2 ∧ u.1.error P.g = M.error P.g) ∧
    l.cost ≤ t*(8*(Fintype.card G:ℝ)/P.L) := by
  induction f with
  | done M X =>
    rw [add_zero] at size
    refine ⟨fun u h => ?_,by simp [Law.cost]⟩
    change u = (M,X) at h
    subst u
    exact ⟨⟨ok,held,size⟩,rfl⟩
  | @more t M X q k tail ih =>
    constructor
    · intro u h
      obtain ⟨v,hv,hu⟩ := (Law.reaches_bind _ _ _).mp h
      obtain ⟨good,hld,count,same⟩ := q.valid ok held v hv
      obtain ⟨ready,e⟩ := (ih v hv good hld (by omega)).1 u hu
      exact ⟨ready,e.trans same⟩
    rw [Law.cost_bind]
    have each (u : Pair G) (h : q.run.reaches u) :
        (k u).cost ≤ t*(8*(Fintype.card G:ℝ)/P.L) := by
      obtain ⟨good,hld,count,_⟩ := q.valid ok held u h
      exact (ih u h good hld (by omega)).2
    exact (add_le_add (q.work ok (by omega)) (q.run.upper each)).trans
      (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm])

abbrev Pool (P : Problem G) (M : State G) := Fill P P.p M ∅

theorem held_empty (P : Problem G) (M : State G) : Held P M ∅ := by
  intro d
  simp [freq]

theorem pool (ok : Within P M) : ∃ l, Pool P M l :=
  fill ok (held_empty P M) (by simp)

theorem pool_bound (ok : Within P M) (f : Pool P M l) :
    (∀ u, l.reaches u → Ready P u.1 u.2 ∧ u.1.error P.g = M.error P.g) ∧
    l.cost ≤ 8*(Fintype.card G:ℝ) := by
  obtain ⟨a,b⟩ := f.bound ok (held_empty P M) (by simp)
  refine ⟨a,b.trans ?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr P.positive),mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr P.pool_le) (by positivity)

end ModularGame.Template
