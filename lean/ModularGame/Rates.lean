import ModularGame.Scales

/-!
# Explicit logarithmic factors for the packing inequalities

Any integer w with n < 2^w and w ≥ 16 can be used. The constants
are chosen for simple proofs uniform in the size of the support.
-/
namespace ModularGame.Few

variable {n L u m d Q R w j : ℕ}

def peak (w : ℕ) := 64*w

def terminal (w : ℕ) := 128*w

def gate (R w : ℕ) := 2^24 * R * w^3

def overlap (n m d w : ℕ) := 4096 * w^2 * (1 + (d*m^2) ⌈/⌉ n)

def spectral (m w : ℕ) := 4096 * m * w

def rate (w : ℕ) := 2^88 * w^9

def steps (m w : ℕ) := 16*m*w

def factor (w : ℕ) := 2^114 * w^10

theorem rate_pos (wp : 0 < w) : 0 < rate w := by unfold rate; positivity

theorem factor_pos (wp : 0 < w) : 0 < factor w := by unfold factor; positivity

theorem gate_cost (rp : 0 < R) (big : 16 ≤ w) :
    4 * gate R w + 1 ≤ R * w^10 := by
  have wp : 0 < w := by omega
  have a : 1 ≤ R*w^3 := Nat.succ_le_of_lt (by positivity)
  have b := Nat.mul_le_mul_left (R*w^3) (Nat.pow_le_pow_left big 7)
  unfold gate
  linarith

theorem append_denominator (wp : 0 < w) (n : ℕ) :
    Append.denominator n (terminal w) (rate w) ≤ n * factor w := by
  have a : 1 + terminal w ≤ 256*w := by unfold terminal; omega
  have b : 1 + 4*rate w ≤ 5*rate w := by have := rate_pos wp; omega
  have c := Nat.mul_le_mul_left (8448*n) (Nat.mul_le_mul a b)
  unfold Append.denominator terminal factor rate at *
  have nn := Nat.zero_le (n*w^10)
  linarith

theorem direct_denominator (wp : 0 < w) (n : ℕ) :
    Direct.denominator n (peak w) (rate w) ≤ n * factor w := by
  have b : 1 + 4*rate w ≤ 5*rate w := by have := rate_pos wp; omega
  have c := Nat.mul_le_mul_left (1536*n*peak w) b
  unfold Direct.denominator peak factor rate at *
  have nn := Nat.zero_le (n*w^10)
  linarith

namespace Stage

theorem direct_rate (s : Stage n L u m) (wp : 0 < w) :
    Direct.Enough n m (max (scale L u m) m) (spectral m w) (rate w) := by
  have a := Nat.mul_le_mul_right m
    ((Nat.mul_le_mul_left m (max_le s.q_le s.initial)).trans s.initial_small)
  have b := Nat.mul_le_mul_left (n*m) (Nat.le_self_pow (by decide : 9 ≠ 0) w)
  have c : 1*(n*m) ≤ w*(n*m) := Nat.mul_le_mul_right (n*m) wp
  have nn := Nat.zero_le (n*m*w^9)
  unfold Direct.Enough spectral rate
  linarith

theorem append_rate (s : Stage n L u m) (wp : 0 < w) (large : L ≤ d)
    (size : R*d ≤ 2*scale L u m) :
    Append.Enough n m d R (terminal w) (gate R w) (overlap n m d w)
      (spectral m w) (rate w) := by
  have p := s.normalized large size
  have a : 1 + terminal w ≤ 256*w := by unfold terminal; omega
  have main := Nat.mul_le_mul_left (n*w^8) (Nat.mul_le_mul a p)
  have size' : R*d*m ≤ 2*n := by
    have e := Nat.mul_le_mul_right m size
    have t := s.scale_small
    linarith
  have q := Nat.mul_le_mul_left (d*m) size'
  have b := Nat.mul_le_mul_left (n*d*m) (Nat.le_self_pow (by decide : 9 ≠ 0) w)
  have c : 1*(n*d*m) ≤ w*(n*d*m) := Nat.mul_le_mul_right (n*d*m) wp
  have nn := Nat.zero_le (n*d*m*w^9)
  unfold Append.Enough gate overlap spectral rate
  linarith only [main,q,b,c,nn]

theorem gain (s : Stage n L u m) (wp : 0 < w) {F Z : ℕ}
    (target : m * scale L u m ≤ F) (den : Z ≤ n * factor w)
    (count : min (m*F) (Z*cap L m) ≤ Z*j) (zp : 0 < Z) :
    m ≤ factor w * L * j := by
  rcases le_total (m*F) (Z*cap L m) with short | capped
  · rw [min_eq_left short] at count
    apply Nat.le_of_mul_le_mul_left _ s.np
    have a := Nat.mul_le_mul_right m s.lower
    have b := Nat.mul_le_mul_right (m*L) s.q_lower
    have c := Nat.mul_le_mul_left (m*L) target
    have e := Nat.mul_le_mul_left L count
    have f := Nat.mul_le_mul_right (j*L) den
    linarith
  · rw [min_eq_right capped] at count
    have le := Nat.le_of_mul_le_mul_left count zp
    have a := Nat.mul_le_mul_right L le
    have b : 1 * (L*j) ≤ factor w * (L*j) := Nat.mul_le_mul_right (L*j) (factor_pos wp)
    have c := s.cap_bounds.1
    linarith

end Stage
end ModularGame.Few
