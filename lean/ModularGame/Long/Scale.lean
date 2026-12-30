import ModularGame.Long.FlowTrial
import ModularGame.WalkSetting

/-!
# Explicit parameters for the flow trial

The numerical hypotheses isolate the eventual comparisons needed
in the long-walk range. The exit and gate capacities use the same
powers as the paper. Taking d smaller is allowed, so we can use
min(d,Q) as the starting scale.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long
open Samples Scale Smooth

variable {m n a w A L d Q R : ℕ}

theorem losses (s : Setting n m a w A L)
    (wide : 131072*A*w^2 ≤ L) :
    errorRate (time w) m n a ≤ 1/64 := by
  have c := s.range
  have left : ((time w:ℝ)+1)^2/a ≤ 1/128 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr c.nonempty)]
    have high : 128*(17*w)^2 ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ s.ap
      linarith only [s.many,wide,s.large,Nat.zero_le (A*w^2)]
    have hi : (128:ℝ)*((time w:ℝ)+1)^2 ≤ a := by
      exact_mod_cast (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left c.steps 2)).trans high
    linarith only [hi]
  have right : (time w:ℝ)*(m/(n:ℝ)) ≤ 1/128 := by
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr c.np)]
    have le : 128*time w*m ≤ n := by
      have low : 128*time w ≤ L := by unfold time; have := s.wide; omega
      exact (Nat.mul_le_mul_right m low).trans ((Nat.mul_comm L m).le.trans s.total)
    have hi : (128:ℝ)*time w*m ≤ n := by exact_mod_cast le
    linarith only [hi]
  unfold errorRate
  linarith only [left,right]

def height (w : ℕ) := 3*(2*w+1)
def rounds (Q d : ℕ) := Q ⌈/⌉ d

theorem limit_le (wp : 1 ≤ w) :
    limit w (4096*w) w ≤ 2^17*(w:ℝ)^3 := by
  have low : (1:ℝ) ≤ w := by exact_mod_cast wp
  have higher := mul_le_mul_of_nonneg_right low (show 0 ≤ (w:ℝ)^2 by positivity)
  have mid := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg w)
  unfold limit
  linarith only [low,mid,higher]

theorem capacities (lo : 1024 ≤ w) (rp : 0 < R) :
    2*(w+1:ℝ)*limit w (4096*w) w ≤ (↑(w^6:ℕ):ℝ) ∧
    (↑(w^6:ℕ):ℝ)+2*w*(w+1:ℝ)*(4*height w*limit w (4096*w) w*R) ≤
      (↑(R*w^10:ℕ):ℝ) := by
  have wp : 1 ≤ w := by omega
  have hi : (1024:ℝ) ≤ w := by exact_mod_cast lo
  have le : (w:ℝ)+1 ≤ 2*w := by linarith
  have cap := limit_le wp
  have nn : 0 ≤ limit w (4096*w) w := by unfold limit; positivity
  have step : (height w:ℝ) ≤ 9*w := by exact_mod_cast (by unfold height; omega : height w ≤ 9*w)
  have big := pow_le_pow_left₀ (by norm_num) hi 2
  have bigger := pow_le_pow_left₀ (by norm_num) hi 4
  have rare : (1:ℝ) ≤ R := by exact_mod_cast rp
  push_cast
  constructor
  · have a := mul_le_mul le cap nn (by positivity)
    linarith only [a,mul_le_mul_of_nonneg_right big (show 0 ≤ (w:ℝ)^4 by positivity),
      show 0 ≤ (w:ℝ)^4 by positivity]
  have a := mul_le_mul le (mul_le_mul step cap nn (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) nn) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ (w:ℝ)*R by positivity),
    mul_le_mul_of_nonneg_right bigger (show 0 ≤ (w:ℝ)^6*R by positivity),
    mul_le_mul_of_nonneg_left rare (show 0 ≤ (w:ℝ)^6 by positivity),
    show 0 ≤ (w:ℝ)^6*R by positivity]

theorem rounds_room (size : 16*w^10 ≤ d) (lo : d ≤ Q) :
    8*m*(rounds Q d*w^10) ≤ m*Q := by
  have high : rounds Q d*d ≤ 2*Q := (Few.ceil_upper Q d).trans (by omega)
  linarith only [Nat.mul_le_mul_left m high,Nat.mul_le_mul_left (m*rounds Q d) size]

theorem trial (s : Setting n m a w A L) (wide : 131072*A*w^2 ≤ L)
    (lo : 1024 ≤ w) (ds : 16*w^10 ≤ d) (le : d ≤ Scale.quota n m L) :
    Trial m n a (Scale.quota n m L) (time w) d (height w) w (rounds (Scale.quota n m L) d)
    (w^6) (rounds (Scale.quota n m L) d*w^10) (4096*w) (Few.spectral m w) w
    (Scale.load A w (Scale.quota n m L)) := by
  have wp := s.range.wp
  have dp : 0 < d := lt_of_lt_of_le (by positivity) ds
  have rp : 0 < rounds (Scale.quota n m L) d := Few.ceil_pos dp s.range.qp
  obtain ⟨exit,gate⟩ := capacities lo rp
  refine ⟨(show 2 ≤ m by have := s.mp; omega).trans
    (Nat.le_mul_of_pos_right _ s.range.qp),s.range.cap,?_,by positivity,?_,
    Few.ceil_lower dp _,exit,gate,by positivity,by positivity,
    rounds_room ds le,losses s wide,s.range.loads⟩
  · unfold Few.spectral
    push_cast
    exact le_of_eq (by ring)
  exact_mod_cast (show 1 ≤ w by omega)

end ModularGame.Long
