import ModularGame.Hierarchy.Finish

/-!
# The complete frequent-value process

At every genuine state change, the remaining computation can
depend on the sampled outcome. Retry draws are independent and
leave the assignment unchanged on failure. One common cutoff t
bounds attempts at each state. Both the exact limiting expected
charge and the probability of finishing are obtained from these
finite truncations.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Hierarchy

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : State G} {L D h : ℕ} {P : Profile G L} {x : I → G}
  {c : ℝ} {cost done : ℕ → ℝ}

inductive Process (P : Profile G L) (x : I → G) (h : ℕ) :
    ℕ → State G → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | finish {D : ℕ} {M : State G} {a b : I ≃ G} {t : ℕ}
      (clean : M.error (P.allow D) = 0) (last : D ≤ L)
      (solved : Finish M L x a b t) :
      Process P x h D M t (fun _ => t) (fun _ => 1)
  | restart {D : ℕ} {M : State G} {c : ℝ} {cost done : ℕ → ℝ}
      (clean : M.error (P.allow D) = 0) (large : L < D)
      (child : Process P x h (halve D) M c cost done) :
      Process P x h D M (↑(Fintype.card G*h:ℕ)+c)
        (fun t => ↑(Fintype.card G*h:ℕ)+cost t) done
  | trial {D : ℕ} {M : State G} {q : Draw G} {c : Atom G → ℝ}
      {cost done : Atom G → ℕ → ℝ} (active : 0 < M.error (P.allow D))
      (rule : Rule P D M q) (nonempty : 0 < q.den)
      (success : 0 < (q.good M (P.allow D)).card)
      (stable : ∀ a ∈ q.flat, a ∉ q.good M (P.allow D) → q.next a.1 = M)
      (children : ∀ a ∈ q.good M (P.allow D),
        Process P x h D (q.next a.1) (c a) (cost a) (done a)) :
      Process P x h D M
        (Retry.mean q.flat (q.good M (P.allow D)) q.fee c)
        (fun t => q.retry M (P.allow D) (fun a => cost a t) t)
        (fun t => Retry.truncate q.flat (q.good M (P.allow D)) 0 (fun a => done a t) t)

theorem process_exists {D : ℕ} {M : State G} (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (counts : ∀ d, P.f d = freq univ x d)
    (big : Fintype.card G < 2^h) (dp : 0 < D) (small : D ≤ Fintype.card G)
    (limit : Limit P D M) :
    ∃ c cost done, Process P x h D M c cost done := by
  by_cases clean : M.error (P.allow D) = 0
  · rcases le_or_gt D L with last|large
    · obtain ⟨a,b,t,solved⟩ := finish size zero counts clean last
      exact ⟨_,_,_,.finish clean last solved⟩
    have bigD : 1 < D := by have := P.lp; omega
    obtain ⟨pos,lt,_⟩ := halve_size bigD
    obtain ⟨c,cost,done,child⟩ := process_exists size zero counts big pos
      (lt.le.trans small) (Hierarchy.restart clean large)
    exact ⟨_,_,_,.restart clean large child⟩
  have ep := Nat.pos_of_ne_zero clean
  obtain ⟨q,rule⟩ := rule_exists P dp ep
  have bound := rule.bound limit small big ep
  have child (a : Atom G) : ∃ c cost done, a ∈ q.good M (P.allow D) →
      Process P x h D (q.next a.1) c cost done := by
    by_cases ha : a ∈ q.good M (P.allow D)
    · obtain ⟨w,step⟩ := bound.legal _ (Draw.inside (q.sub _ _ ha))
      have decrease := Draw.less ha
      obtain ⟨c,cost,done,sub⟩ := process_exists size zero counts big dp small (limit.preserve step)
      exact ⟨c,cost,done,fun _ => sub⟩
    exact ⟨0,fun _ => 0,fun _ => 0,fun h => False.elim (ha h)⟩
  choose c cost done children using child
  exact ⟨_,_,_,.trial ep rule bound.positive (bound.success ep) (fun _ ha => rule.failed ha)
    children⟩
termination_by (D,M.error (P.allow D))
decreasing_by
  · exact Prod.Lex.left _ _ lt
  exact Prod.Lex.right _ decrease

theorem Process.tends (run : Process P x h D M c cost done) :
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) := by
  induction run with
  | finish => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | restart _ _ _ ih => exact ⟨ih.1.const_add _,ih.2⟩
  | @trial D M q c cost done _ _ pos success _ _ ih =>
    refine ⟨?_,Retry.iterated_success (q.sub _ _) success
      (c:=done) (fun a ha => (ih a ha).2)⟩
    rw [tendsto_congr (fun t => Draw.retry_eq pos M (P.allow D) (fun a => cost a t) t)]
    exact Retry.iterated_limit (q.sub _ _) success q.fee (c:=cost) (fun a ha => (ih a ha).1)

theorem Process.bound (run : Process P x h D M c cost done)
    (hp : 0 < h) (big : Fintype.card G < 2^h) (small : D ≤ Fintype.card G)
    (limit : Limit P D M) : c ≤ value M (P.allow D) L D h := by
  induction run with
  | finish _ _ solved => exact solved.cost _ _ _
  | @restart D M c cost done clean large _ ih =>
    have bigD : 1 < D := by have := P.lp; omega
    have le := ih ((halve_size bigD).2.1.le.trans small) (Hierarchy.restart clean large)
    exact (add_le_add le_rfl le).trans (restart_cost clean large hp big)
  | @trial D M q c cost done ep rule _ _ _ _ ih =>
    have b := rule.bound limit small big ep
    apply b.mean P.lp ep D
    intro a ha
    obtain ⟨w,op⟩ := b.legal _ (Draw.inside (q.sub _ _ ha))
    exact ih a ha small (limit.preserve op)

end ModularGame.Hierarchy
