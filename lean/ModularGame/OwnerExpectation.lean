import ModularGame.OwnerMass

/-!
# Adaptive collection with an arbitrary fixed comparison matrix

Bound the quadratic form of the sum of all rows in expectation
before the dependent completing permutation has been chosen.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth
open Many Many.State

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {X Y U : Finset G} {S : State I G} {x : I → G} {M : Matching I G}
  {m k j : ℕ} {b : ℝ} {K : Matrix G G ℝ}

def RowBound (K : Matrix G G ℝ) (X Y : Finset G) (b : ℝ) :=
  ∀ R, Separate R → form K (initial X Y R) ≤ b

def score (K : Matrix G G ℝ) (X Y : Finset G) (S : State I G) :=
  form K (histogram S X Y)

def unit (n k : ℕ) (b : ℝ) := b + 2*k*(4/(n:ℝ))

theorem increment (r : Bi K) (bound : RowBound K X Y b)
    (h : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m)
    (xp : 0 < X.card) (yp : 0 < Y.card) (le : S.held.card ≤ k) :
    ∑ p ∈ S.pool U, score K X Y (S.next x p) ≤
      (S.pool U).card * (score K X Y S + unit (Fintype.card G) k b) := by
  let f (p : G × G) := initial X Y (S.read x p)
  have low (p : G × G) (hp : p ∈ S.pool U) : form K (f p) ≤ b :=
    bound _ (owner_sep (Mixing.swap_valid h.ok (event hp)) (S.collected x p))
  have cross := r.increment (normalize_nn X Y (S.counts X Y)) (histogram_mass xp yp le)
    (by positivity) (initial_mean h room xp yp) low
  rw [sum_congr rfl (g:=fun p => form K (histogram S X Y + f p))
    (fun p hp => by rw [score,histogram_next h hp])]
  rw [unit,← add_assoc]
  exact cross

theorem future (r : Bi K) (bound : RowBound K X Y b)
    (h : S.Ready x U m) (room : 2*(U.card+k) ≤ m)
    (xp : 0 < X.card) (yp : 0 < Y.card) (le : S.held.card + j ≤ k) :
    forecast x U (score K X Y) j S ≤ score K X Y S + j*unit (Fintype.card G) k b := by
  induction j generalizing S with
  | zero => simp [forecast]
  | succ j ih =>
    have child (p : G × G) (hp : p ∈ S.pool U) :
        forecast x U (score K X Y) j (S.next x p) ≤
        score K X Y (S.next x p) + j*unit (Fintype.card G) k b :=
      ih (h.child hp) (by rw [h.card hp]; omega)
    have sum := sum_le_sum child
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
    have pos : (0:ℝ) < (S.pool U).card := Nat.cast_pos.mpr (h.pos (by omega) (by omega))
    have step := increment r bound h (by omega) xp yp (by omega : S.held.card ≤ k)
    rw [forecast,div_le_iff₀ pos,Nat.cast_succ]
    linarith only [sum,step]

theorem expectation (r : Bi K) (bound : RowBound K X Y b)
    (ok : M.Valid x) (sub : U ⊆ M.holes) (room : 2*(U.card+k) ≤ M.holes.card)
    (xp : 0 < X.card) (yp : 0 < Y.card) :
    forecast x U (score K X Y) k (init M) ≤ k*unit (Fintype.card G) k b := by
  have h := future r bound (State.initial ok sub) room xp yp
    (by simp [init] : (init M).held.card + k ≤ k)
  have e : histogram (init M) X Y = 0 := by
    funext g
    simp [histogram,normalize,counts,init]
  rwa [score,e,form,zero_dotProduct,zero_add] at h

end ModularGame.Smooth
