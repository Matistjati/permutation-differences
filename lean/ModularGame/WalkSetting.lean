import ModularGame.WalkParameters
import ModularGame.WalkRestart

/-!
# The short sampled walk bound in the paper's size range

For 2L ≤ m and m² L ≤ 4n take Q = ceil(n/(mL)). This covers all
integer m up to ceil(sqrt(n/L)) when L ≤ n. The pool-size hypothesis
is m ≤ A a. Only L ≥ 32768 A w² is needed for the discard estimates.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Samples.Scale

variable {n m a w A K Q L g limit : ℕ}

def quota (n m L : ℕ) := n ⌈/⌉ (m*L)

structure Setting (n m a w A L : ℕ) : Prop where
  big : n < 2^w
  lo : 16 ≤ w
  ap : 0 < A
  many : m ≤ A*a
  pool : a ≤ n
  threshold : 32768*A*w^2 ≤ L
  large : 2*L ≤ m
  small : m^2*L ≤ 4*n

theorem Setting.wide (s : Setting n m a w A L) : 32768*w ≤ L := by
  have wp := s.lo
  have sq : w ≤ w^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  apply le_trans _ s.threshold
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ s.ap) sq

theorem Setting.room (s : Setting n m a w A L) : 4*(time w+1) ≤ m := by
  have := s.wide
  have := s.lo
  have := s.large
  unfold time
  omega

theorem Setting.lp (s : Setting n m a w A L) : 0 < L := by
  have := s.lo
  have := s.wide
  omega

theorem Setting.mp (s : Setting n m a w A L) : 4 ≤ m := by
  have := s.room
  omega

theorem Setting.cover (s : Setting n m a w A L) : n ≤ m*quota n m L*L := by
  have p := Few.ceil_lower (Nat.mul_pos (by have := s.mp; omega : 0 < m) s.lp) n
  unfold quota
  linarith only [p]

theorem Setting.total (s : Setting n m a w A L) : m*L ≤ n := by
  have line := Nat.mul_le_mul_right (m*L) s.mp
  linarith only [line,s.small]

theorem Setting.range (s : Setting n m a w A L) : Range n m a w A (quota n m L) := by
  have mp : 0 < m := by have := s.mp; omega
  have np := (Nat.mul_pos mp s.lp).trans_le s.total
  refine ⟨s.big,s.lo,Few.ceil_pos (Nat.mul_pos mp s.lp) np,s.ap,s.room,?_,
    s.many,s.pool,?_,?_⟩
  · have high := Few.ceil_upper n (m*L)
    have lp : 2 ≤ L := by have := s.wide; have := s.lo; omega
    apply Nat.le_of_mul_le_mul_right _ s.lp
    unfold quota
    linarith only [high,s.total,Nat.mul_le_mul_left n lp]
  · apply Nat.le_of_mul_le_mul_left _ s.ap
    linarith only [s.many,s.threshold,s.large,Nat.zero_le (A*w^2)]
  have low : 512*w ≤ L := by have := s.wide; omega
  exact (Nat.mul_le_mul_right m low).trans ((Nat.mul_comm L m).le.trans s.total)

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {x : I → G} {X : Finset I} {M : Matching I G}
  {D : Finset (AddChar G ℂ)}

theorem gain_bound (s : Setting n m a w A L)
    (amount : sufficient n m (quota n m L) (moment K w) (ratio A w) limit g) :
    min (L*limit) m ≤ 2^51 * (A+1) * (K+1) * w^3 * L * g :=
  (gain s.range.np s.range.wp s.cover amount).trans
    (Nat.mul_le_mul_right g (denominator_bound s.range.wp))

variable [DecidableEq I] [Fintype I] [Nonempty ↥X]

theorem short_walk (ok : M.Valid x) (dis : Disjoint M.used X)
    (s : Setting (Fintype.card G) M.holes.card X.card w A L)
    (few : Smooth.Exceptions (law (values x X)) D)
    (size : quota (Fintype.card G) M.holes.card L * D.card ≤ K*Fintype.card G)
    (policy : Policy x X (quota (Fintype.card G) M.holes.card L) (time w)) :
    let Q := quota (Fintype.card G) M.holes.card L
    let p := Mixing.forecast x (policy.rate (moment K w) (load A w Q) (ratio A w))
      (Few.steps M.holes.card w) M
    let b := charge x M Q (time w) w
    105/512 ≤ p ∧ p ≤ 1 ∧ Tendsto (restart p p) atTop (nhds 1) ∧
      Tendsto (restart p b) atTop (nhds (b/p)) ∧ b/p ≤ 180*(Fintype.card G:ℝ)*w :=
  policy.retry ok dis (s.range.conditions few size) s.range.samples

end ModularGame.Samples.Scale
