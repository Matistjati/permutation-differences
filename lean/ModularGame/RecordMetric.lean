import ModularGame.RecordCost

/-!
# Joint collection potential

One scalar potential combines endpoint energy, stale records
and reversal work. All estimates are in integer arithmetic before
division by the number of eligible draws.
-/
open Finset
noncomputable section
namespace ModularGame.Many.State
open Matching Mixing

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {S : State I G} {x : I → G} {U X Y : Finset G}
  {p : G × G} {n m k Δ : ℕ}

def counts (S : State I G) (X Y : Finset G) (d : G) :=
  ∑ t ∈ S.held, row X Y (S.data t) d

theorem counts_mass (S : State I G) (X Y : Finset G) :
    ∑ d, S.counts X Y d ≤ S.held.card*(X.card*Y.card) := by
  unfold counts
  rw [sum_comm]
  simpa only [smul_eq_mul] using sum_le_card_nsmul S.held
    (fun t => ∑ d, row X Y (S.data t) d) _ (fun t _ => row_mass X Y (S.data t))

theorem Ready.counts_add (a : S.Ready x U m) (hp : p ∈ S.pool U) (X Y : Finset G) :
    (S.next x p).counts X Y = S.counts X Y + row X Y (S.read x p) := by
  have fresh : S.collected x p ∉ S.held := fun h => a.new hp (mem_union_right _ h)
  ext d
  simp only [counts,Pi.add_apply,next,sum_insert fresh,Function.update_self]
  rw [add_comm]
  exact congrArg (· + _) (sum_congr rfl fun t ht => by
    rw [Function.update_of_ne (show t ≠ S.collected x p from fun e => fresh (e ▸ ht))])

def energyUnit (n k a b Δ : ℕ) := n * (a*(b+a*Δ)) + 8*k*(a*b)^2

theorem Ready.energy_scaled (a : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m)
    (le : S.held.card ≤ k) (sparse : Sparse Y Δ) (X : Finset G) :
    Fintype.card G * (∑ p ∈ S.pool U, energy ((S.next x p).counts X Y)) ≤
      (S.pool U).card * (Fintype.card G*energy (S.counts X Y) +
        energyUnit (Fintype.card G) k X.card Y.card Δ) := by
  have size := (S.counts_mass X Y).trans (Nat.mul_le_mul_right _ le)
  have st := step_energy a.ok (pair_ok a.ok) (P:=S.ends U) sdiff_subset
    (a.half room) sparse size
  have eq (p : G × G) (hp : p ∈ S.pool U) :
      energy ((S.next x p).counts X Y) = energy (S.counts X Y + row X Y (S.read x p)) := by
    rw [a.counts_add hp]
  rw [sum_congr rfl eq,energyUnit,← add_assoc,← Nat.mul_add]
  exact st

def score (S : State I G) (x : I → G) (X Y : Finset G) (m k Δ : ℕ) :=
  let n := Fintype.card G
  let B := energyUnit n k X.card Y.card Δ
  (k*X.card*n)*(n*energy (S.counts X Y)) + (B*n)*(m*S.lost x X) +
    (B*(k*X.card))*(m*S.work)

def unit (n k a b Δ : ℕ) := energyUnit n k a b Δ * (k*a) * n

theorem Ready.step (a : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m)
    (le : S.held.card ≤ k) (sparse : Sparse Y Δ) (X : Finset G) :
    ∑ p ∈ S.pool U, (S.next x p).score x X Y m k Δ ≤
      (S.pool U).card * (S.score x X Y m k Δ + 5*unit (Fintype.card G) k X.card Y.card Δ) := by
  let n := Fintype.card G
  let B := energyUnit n k X.card Y.card Δ
  have e := Nat.mul_le_mul_left (k*X.card*n) (a.energy_scaled room le sparse X)
  have d := Nat.mul_le_mul_left (B*n) (a.loss_scaled room le X)
  have c := Nat.mul_le_mul_left (B*(k*X.card)) (a.work_scaled room)
  simp only [score,sum_add_distrib,← mul_sum,unit]
  unfold B n at *
  linarith only [e,d,c]

end ModularGame.Many.State
