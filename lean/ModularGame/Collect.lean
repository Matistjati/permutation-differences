import ModularGame.CollectTrial

/-!
# Collection trace

Starting from any valid matching and any admissible set of protected
holes, at least half the probability mass of the collection experiment
achieves the three guarantees simultaneously.
-/
open Finset
noncomputable section
namespace ModularGame.Many.State
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {S T : State I G} {M : Matching I G} {x : I → G} {U X Y : Finset G}
  {m k j Δ : ℕ}

inductive History (x : I → G) (U : Finset G) : State I G → ℕ → State I G → Prop
  | nil (S : State I G) : History x U S 0 S
  | step {S T : State I G} {p : G × G} {j : ℕ} (choice : p ∈ S.pool U)
      (later : History x U (S.next x p) j T) : History x U S (j+1) T

theorem History.final (h : History x U S j T) (a : S.Ready x U m) :
    T.Ready x U m ∧ T.held.card = S.held.card + j ∧ T.current.used = S.current.used := by
  induction h with
  | nil => exact ⟨a,rfl,rfl⟩
  | step choice _ ih =>
    obtain ⟨ok,eq,used⟩ := ih (a.child choice)
    rw [a.card choice] at eq
    exact ⟨ok,by omega,used⟩

theorem Ready.unsuccessful (a : S.Ready x U m) (protect : 4*U.card ≤ m)
    (kp : 0 < k) (small : 40*k ≤ m) (le : S.held.card + j ≤ k)
    (bad : ∀ T, History x U S j T → ¬ T.Quality x X Y k Δ) :
    forecast x U (failed x X Y k Δ) j S = 1 := by
  induction j generalizing S with
  | zero => rw [forecast,failed,ite_eq_right (bad _ (.nil _))]
  | succ j ih =>
    have child (p : G × G) (hp : p ∈ S.pool U) :
        forecast x U (failed x X Y k Δ) j (S.next x p) = 1 :=
      ih (a.child hp) (by rw [a.card hp]; omega) (fun _ h => bad _ (.step hp h))
    have pos : (0:ℝ) < (S.pool U).card :=
      Nat.cast_pos.mpr (a.pos (by omega) (by omega))
    rw [forecast,sum_congr rfl child,sum_const,nsmul_eq_mul,mul_one,div_self pos.ne']

theorem probability (ok : M.Valid x) (sub : U ⊆ M.holes)
    (protect : 4*U.card ≤ M.holes.card) (xp : 0 < X.card) (yp : 0 < Y.card)
    (kp : 0 < k) (small : 40*k ≤ M.holes.card) (sparse : Sparse Y Δ) :
    forecast x U (failed x X Y k Δ) k (init M) ≤ 1/2 := by
  have h := (initial ok sub).future protect xp yp kp small sparse
    (by simp [init] : (init M).held.card + k ≤ k)
  have zero : (init M).score x X Y M.holes.card k Δ = 0 := by
    simp [score,lost,counts,init,energy]
  rw [zero,Nat.cast_zero,zero_add] at h
  have np := Fintype.card_pos (α:=G)
  have bp : 0 < unit (Fintype.card G) k X.card Y.card Δ := by unfold unit energyUnit; positivity
  apply le_of_mul_le_mul_left _
    (show (0:ℝ) < limit (Fintype.card G) k X.card Y.card Δ by unfold limit; positivity)
  unfold limit at *
  push_cast at *
  linarith only [h]

theorem collect (ok : M.Valid x) (sub : U ⊆ M.holes)
    (protect : 4*U.card ≤ M.holes.card) (xp : 0 < X.card) (yp : 0 < Y.card)
    (kp : 0 < k) (small : 40*k ≤ M.holes.card) (sparse : Sparse Y Δ) :
    ∃ T, History x U (init M) k T ∧ T.Ready x U M.holes.card ∧
      T.held.card = k ∧ T.current.used = M.used ∧ T.Quality x X Y k Δ := by
  have good : ∃ T, History x U (init M) k T ∧ T.Quality x X Y k Δ := by
    by_contra! h
    have e := (initial ok sub).unsuccessful protect kp small
      (by simp [init] : (init M).held.card + k ≤ k) h
    linarith only [e,probability ok sub protect xp yp kp small sparse]
  obtain ⟨T,run,q⟩ := good
  obtain ⟨ready,count,used⟩ := run.final (initial ok sub)
  exact ⟨T,run,ready,by simpa [init] using count,used,q⟩

end ModularGame.Many.State
