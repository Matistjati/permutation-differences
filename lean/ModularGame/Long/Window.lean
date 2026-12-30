import ModularGame.Long.FlowMain
import ModularGame.Long.Endgame
import ModularGame.Errors

/-!
# Coarse hypotheses and the fixed parameters of a long batch
-/
noncomputable section
namespace ModularGame.Long
open Samples Scale

def length (n m d L : ℕ) := rounds (Scale.quota n m L) d

structure Window (n m a z d w L Λ : ℕ) : Prop where
  big : n < 2^w
  lo : 1024 ≤ w
  wide : w^80 ≤ L
  slack : w^100 ≤ Λ
  large : 2*L ≤ m
  small : m^2*L ≤ 4*n
  side : m*L^2 ≤ n
  first : m ≤ a
  total : a ≤ n
  last : m ≤ z
  product : m*z ≤ n
  seed : L^2 ≤ 256*d
  above : d ≤ Scale.quota n m L
  below : Scale.quota n m L ≤ L^3
  short : length n m d L * w^40 ≤ L

structure ListRange (m n d b e w L : ℕ) : Prop where
  many : m ≤ b
  cap : b ≤ n
  error : 128*(m+e)*(time w + length n m d L + 2) ≤ n

def params (n m z d w L : ℕ) : Params where
  N := m*Scale.quota n m L
  A := Few.spectral m w
  b := 32*length n m d L*w^10
  B := w^8
  c := time w+4
  d := Scale.load 1 w (Scale.quota n m L)
  p := w^40
  L := L
  K := Few.overlap n m z w

namespace Window
variable {n m a z d w L Λ : ℕ} (u : Window n m a z d w L Λ)
include u

theorem wp : 0 < w := by have := u.lo; omega

theorem lower : 131072*1*w^2 ≤ L := by
  have high := Nat.pow_le_pow_left u.lo 2
  have pow := Nat.mul_le_mul_right (w^2) high
  exact (show 131072*1*w^2 ≤ w^4 by linarith only [pow,Nat.zero_le (w^2)]).trans
    ((Nat.pow_le_pow_right u.wp (show 4 ≤ 80 by decide)).trans u.wide)

theorem setting : Setting n m a w 1 L :=
  ⟨u.big,by have := u.lo; omega,by decide,by simpa using u.first,u.total,
    by have := u.lower; omega,u.large,u.small⟩

theorem seed_large : 16*w^10 ≤ d := by
  have h := u.wp
  have high := Nat.pow_le_pow_left u.lo 2
  have step : 4096*w^10 ≤ w^12 := by
    linarith only [Nat.mul_le_mul_right (w^10) high,Nat.zero_le (w^10)]
  have scale := (Nat.pow_le_pow_right h (show 12 ≤ 80 by decide)).trans u.wide
  have lp := u.setting.lp
  have sq : L ≤ L^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ lp
  have := u.seed
  omega

theorem dp : 0 < d := by
  have := u.wp
  exact lt_of_lt_of_le (by positivity) u.seed_large

theorem rp : 0 < length n m d L := Few.ceil_pos u.dp u.setting.range.qp

theorem zle : z ≤ n := (Nat.le_mul_of_pos_left _ u.setting.range.mp).trans u.product

theorem last_setting : Setting n m z w 1 L :=
  ⟨u.big,u.setting.lo,by decide,by simpa using u.last,u.zle,u.setting.threshold,u.large,u.small⟩

end Window
end ModularGame.Long
