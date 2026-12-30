import ModularGame.TemplateCut.Kernel

/-!
# All exchange requests in one bounded correction block

Every draw costs one unit. On acceptance we also charge the traversal
length in the original matching. No later request, reset or round runs
after an exchange timeout. The reset and installation attempts are
already bounded and use their given finite trees.
-/
open Finset Filter
noncomputable section
namespace ModularGame.TemplateCut
open Template Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {X : Finset G} {n : ℕ}

def draw (q : Request P M X) : Cap (Pair G) :=
  let Ω := Mixing.events (index M.S)
  ⟨Retry.truncate Ω q.accept 1 q.toll,
   Retry.truncate Ω q.accept 0 (fun _ => 1),
   fun t u => Retry.truncate Ω q.accept 0 (fun z => u (q.next z)) t⟩

theorem draw_valid (q : Request P M X) : Valid q.run (draw q) := by
  let Ω := Mixing.events (index M.S)
  have sub : q.accept ⊆ Ω := filter_subset _ _
  have ok (z) (hz : z ∈ q.accept) : q.run.reaches (q.next z) := ⟨z,hz,rfl⟩
  have toll (z) (_ : z ∈ q.accept) : 0 ≤ q.toll z := Nat.cast_nonneg _
  refine ⟨?_,?_,fun t => Retry.truncate_nonneg zero_le_one toll t,?_,?_,?_⟩
  · intro t
    exact Outputs.truncated sub q.positive (d:=fun _ => 1)
      (E:=fun z u => u (q.next z))
      (fun z hz => ⟨Support.Moment.point (ok z hz),le_rfl⟩) t
  · intro u nn
    exact Outputs.truncated_mono sub q.positive (fun z _ => u (q.next z))
      (fun _ _ _ => nn _) (fun _ _ => monotone_const)
  · apply monotone_nat_of_le_succ
    intro t
    change Retry.truncate Ω q.accept 1 q.toll t ≤ Retry.truncate Ω q.accept 1 q.toll (t+1)
    induction t with
    | zero => exact Retry.truncate_nonneg zero_le_one toll 1
    | succ t ih =>
      have step (i j : ℕ) (le : Retry.truncate Ω q.accept 1 q.toll i ≤
          Retry.truncate Ω q.accept 1 q.toll j) :
          Retry.truncate Ω q.accept 1 q.toll (i+1) ≤
          Retry.truncate Ω q.accept 1 q.toll (j+1) := by
        rw [Retry.truncate,Retry.truncate]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro z _
        apply add_le_add le_rfl
        split
        · exact le_rfl
        exact le
      exact step t (t+1) ih
  · have lim := Retry.limit sub q.positive 1 q.toll
    simpa only [draw,Request.run,Law.cost,sum_const_zero,zero_div,add_zero,Request.price]
      using lim
  intro f g lim
  have convergence := Retry.iterated_limit sub q.positive 0
    (c:=fun z t => f t (q.next z)) (pay:=fun z => g (q.next z))
    (fun z hz => lim _ (ok z hz))
  simpa only [draw,Request.run,Law.mean,Retry.mean,mul_zero,zero_add] using convergence

inductive Filled (P : Problem G) : ℕ → State G → Finset G → Law (Pair G) → Cap (Pair G) → Prop
  | done (M : State G) (X : Finset G) :
      Filled P 0 M X (.atom (M,X)) (.fixed (.atom (M,X)))
  | more {t : ℕ} {M : State G} {X : Finset G} (q : Request P M X)
      {k : Pair G → Law (Pair G)} {H : Pair G → Cap (Pair G)}
      (tail : ∀ u, q.run.reaches u → Filled P t u.1 u.2 (k u) (H u)) :
      Filled P (t+1) M X (q.run.bind k) ((draw q).thenRun H)

variable {a : Law (Pair G)} {W : Cap (Pair G)}

theorem fill (run : Fill P n M X a) : ∃ W, Filled P n M X a W := by
  induction run with
  | done M X => exact ⟨_,.done M X⟩
  | more q _ ih =>
    choose! H ok using ih
    exact ⟨_,.more q ok⟩

theorem Filled.valid (run : Filled P n M X a W) : Valid a W := by
  induction run with
  | done M X => exact .fixed _
  | more q _ ih => exact (draw_valid q).thenRun ih

variable {l : Law (State G)} {J : Cap (State G)}

def Step (P : Problem G) (M : State G) (l : Law (State G)) (J : Cap (State G)) :=
  ∃ (a : Law (Pair G)) (k : Pair G → Law (State G)) (W : Cap (Pair G)),
    Filled P P.p M ∅ a W ∧ (∀ u, a.reaches u → Attempt P u.1 u.2 (k u)) ∧
    l = a.bind k ∧ J = W.thenRun (fun u => .fixed (k u))

theorem step (run : Round P M l) : ∃ J, Step P M l J := by
  obtain ⟨a,k,pool,rfl,ready⟩ := run
  obtain ⟨W,op⟩ := fill pool
  exact ⟨_,a,k,W,op,ready,rfl,rfl⟩

theorem Step.valid (run : Step P M l J) : Valid l J := by
  obtain ⟨a,k,W,op,_,rfl,rfl⟩ := run
  exact op.valid.thenRun (fun _ _ => .fixed _)

inductive Block (P : Problem G) : ℕ → State G → Law (State G) → Cap (State G) → Prop
  | none (M : State G) : Block P 0 M (.atom M) (.fixed (.atom M))
  | done {t : ℕ} {M : State G} (stop : finished P M) :
      Block P t M (.atom M) (.fixed (.atom M))
  | more {t : ℕ} {M : State G} {r : Law (State G)} {k : State G → Law (State G)}
      {A : Cap (State G)} {H : State G → Cap (State G)}
      (live : P.L < M.error P.g) (trial : Step P M r A)
      (next : ∀ N, r.reaches N → Block P t N (k N) (H N)) :
      Block P (t+1) M (r.bind k) (A.thenRun H)

theorem block (run : Rounds P n M l) : ∃ J, Block P n M l J := by
  induction run with
  | none M => exact ⟨_,.none M⟩
  | done stop => exact ⟨_,.done stop⟩
  | more live trial _ ih =>
    obtain ⟨A,ok⟩ := step trial
    choose! H kids using ih
    exact ⟨_,.more live ok kids⟩

theorem Block.valid (run : Block P n M l J) : Valid l J := by
  induction run with
  | none M => exact .fixed _
  | done => exact .fixed _
  | more live trial _ ih => exact trial.valid.thenRun ih

end ModularGame.TemplateCut
