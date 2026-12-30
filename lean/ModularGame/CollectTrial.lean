import ModularGame.RecordMetric

/-!
# Probability of simultaneous collection guarantees

The success predicate includes reversal work, the number of stale
records and the full energy estimate. The finite adaptive experiment
assumes no independence between these three quantities.
-/
open Finset
noncomputable section
namespace ModularGame.Many.State
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {S : State I G} {x : I → G} {U X Y : Finset G}
  {p : G × G} {n m k j Δ : ℕ}

def Quality (S : State I G) (x : I → G) (X Y : Finset G) (k Δ : ℕ) :=
  Fintype.card G*energy (S.counts X Y) ≤
    10*k*energyUnit (Fintype.card G) k X.card Y.card Δ ∧
  4*S.lost x X ≤ k*X.card ∧ S.work ≤ Fintype.card G

open scoped Classical in
def failed (x : I → G) (X Y : Finset G) (k Δ : ℕ) (S : State I G) : ℝ :=
  if S.Quality x X Y k Δ then 0 else 1

def forecast (x : I → G) (U : Finset G) (pay : State I G → ℝ) : ℕ → State I G → ℝ
  | 0, S => pay S
  | j+1, S => (∑ p ∈ S.pool U, forecast x U pay j (S.next x p)) / (S.pool U).card

theorem sufficient (xp : 0 < X.card) (yp : 0 < Y.card) (kp : 0 < k) (small : 40*k ≤ m)
    (bound : S.score x X Y m k Δ ≤ 10*k*unit (Fintype.card G) k X.card Y.card Δ) :
    S.Quality x X Y k Δ := by
  let n := Fintype.card G
  let B := energyUnit n k X.card Y.card Δ
  have np : 0 < n := Fintype.card_pos
  have bp : 0 < B := by unfold B energyUnit; positivity
  change (k*X.card*n)*(n*energy (S.counts X Y)) + (B*n)*(m*S.lost x X) +
    (B*(k*X.card))*(m*S.work) ≤ 10*k*(B*(k*X.card)*n) at bound
  refine ⟨?_,?_,?_⟩
  · have le : (k*X.card*n)*(n*energy (S.counts X Y)) ≤ 10*k*(B*(k*X.card)*n) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k*X.card*n by positivity)
    exact le.trans (le_of_eq (by change _ = _ * (10*k*B); ring))
  · have le : (B*n)*(m*S.lost x X) ≤ 10*k*(B*(k*X.card)*n) := by omega
    have low := Nat.mul_le_mul_right (S.lost x X) small
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10*k*B*n by positivity)
    linarith only [le,Nat.mul_le_mul_left (B*n) low]
  · have le : (B*(k*X.card))*(m*S.work) ≤ 10*k*(B*(k*X.card)*n) := by omega
    have low := Nat.mul_le_mul_right S.work (show 10*k ≤ m by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10*k*B*(k*X.card) by positivity)
    change _ ≤ _ * n
    linarith only [le,Nat.mul_le_mul_left (B*(k*X.card)) low]

def limit (n k a b Δ : ℕ) := 10*k*unit n k a b Δ

theorem Ready.future (a : S.Ready x U m) (protect : 4*U.card ≤ m)
    (xp : 0 < X.card) (yp : 0 < Y.card) (kp : 0 < k) (small : 40*k ≤ m)
    (sparse : Sparse Y Δ) (le : S.held.card + j ≤ k) :
    (limit (Fintype.card G) k X.card Y.card Δ:ℝ) * forecast x U (failed x X Y k Δ) j S ≤
      S.score x X Y m k Δ + (j:ℝ) * (5*unit (Fintype.card G) k X.card Y.card Δ) := by
  induction j generalizing S with
  | zero =>
    rw [forecast,failed,Nat.cast_zero,zero_mul,add_zero]
    split
    next => rw [mul_zero]; positivity
    next bad =>
      rw [mul_one]
      exact Nat.cast_le.mpr (le_of_not_ge (fun h => bad (sufficient xp yp kp small h)))
  | succ j ih =>
    let C := (limit (Fintype.card G) k X.card Y.card Δ:ℝ)
    let B := (5:ℝ)*unit (Fintype.card G) k X.card Y.card Δ
    have room : 2*(U.card+S.held.card) ≤ m := by omega
    have pos : (0:ℝ) < (S.pool U).card := Nat.cast_pos.mpr (a.pos room (by omega))
    have child (p : G × G) (hp : p ∈ S.pool U) :
        C*forecast x U (failed x X Y k Δ) j (S.next x p) ≤
          (S.next x p).score x X Y m k Δ + (j:ℝ)*B :=
      ih (a.child hp) (by rw [a.card hp]; omega)
    have h := sum_le_sum child
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
    have step : ∑ p ∈ S.pool U, ((S.next x p).score x X Y m k Δ:ℝ) ≤
        (S.pool U).card * ((S.score x X Y m k Δ:ℝ)+B) := by
      unfold B
      exact_mod_cast a.step room (by omega : S.held.card ≤ k) sparse X
    rw [forecast,← mul_div_assoc,div_le_iff₀ pos]
    apply h.trans
    unfold B at *
    rw [Nat.cast_succ]
    linarith only [step]

end ModularGame.Many.State
