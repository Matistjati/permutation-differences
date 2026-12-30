import ModularGame.ManyRun
import ModularGame.FewBound

/-!
# Initial scales for the many-value construction

The integer b = L(⌊√L⌋+1) is sufficient for the prefix bound.
At large orders the number of copies set aside for the static
alternative is a small fraction of u. Smaller orders can use the
same elementary fallback as the few-value construction.
-/
namespace ModularGame.Many

variable {n L u b d w : ℕ}

def initial (L : ℕ) := L*(L.sqrt+1)

structure Setup (n L u b : ℕ) : Prop where
  large : 2^20 ≤ L
  power : n ≤ L^4
  scale : Few.Stage n L u u
  width : L ≤ b
  low : n ≤ L*b^2
  small : 32*b ≤ u
  cap : L^2*u ≤ 2*n
  room : 10*(b+b*u) ≤ n

theorem root_gap (large : 2^20 ≤ L) : 512*(L.sqrt+1) ≤ L := by
  have root : 1024 ≤ L.sqrt := Nat.le_sqrt.mpr (by norm_num at large ⊢; exact large)
  have h := (Nat.mul_le_mul_right L.sqrt root).trans (Nat.sqrt_le L)
  omega

theorem setup (large : 2^20 ≤ L) (lo : (L-1)^4 < n) (hi : n ≤ L^4) :
    Setup n L (n ⌈/⌉ (L^2)) (initial L) := by
  let b := initial L
  let u := n ⌈/⌉ (L^2)
  have s : Few.Stage n L u u := Few.scales (by omega) lo hi
  have root : L^4 ≤ 16*n := s.root
  have pos := pow_pos s.lp 2
  have l2 : L^2 ≤ n := by
    have le := Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left (by omega : 4 ≤ L) 2)
    linarith
  have lower : L^2 ≤ 16*u := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [s.lower,root]
  have upper : L^2*u ≤ 2*n := by
    rw [mul_comm]
    exact (Few.ceil_upper n _).trans (by omega)
  have bound : 512*b ≤ L^2 := by
    unfold b initial
    linarith only [Nat.mul_le_mul_left L (root_gap large)]
  have low : n ≤ L*b^2 := by
    have e : L < (L.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt L
    unfold b initial
    linarith only [hi,Nat.mul_le_mul_left (L^3) e.le]
  have room : 10*(b+b*u) ≤ n := by
    have bu := Nat.le_mul_of_pos_right b s.mp
    linarith only [bu,Nat.mul_le_mul_right u bound,upper,Nat.zero_le n]
  exact ⟨large,hi,s,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),low,by change 32*b ≤ u; omega,
    upper,room⟩

namespace Setup

theorem normal (s : Setup n L u b) : 128 ≤ L := by have := s.large; omega

theorem order (s : Setup n L u b) : b ≤ n := by
  have := s.small
  have := s.scale.order_le
  omega

theorem enough (s : Setup n L u b) : 4 ≤ b := by
  have := s.normal
  have := s.width
  omega

theorem base (s : Setup n L u b) (le : u ≤ 2*d) : Block.Base n L b d 2 := by
  refine ⟨s.scale.lp,by decide,s.enough,s.low.trans ?_,s.scale.lower.trans ?_⟩
  · linarith [Nat.zero_le (L*b^2)]
  · exact Nat.mul_le_mul_right _ (le.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

theorem cost (s : Setup n L u b) (big : n < 2^w) (wp : 0 < w) :
    Block.totalCost n L 2 w ≤ 34000*n*L*w^13 := by
  have le : Block.totalCost n L 2 w ≤ 2*Block.totalCost n L 1 w := by
    unfold Block.totalCost Block.unitCost
    linarith only [Nat.zero_le (Block.initialCost n L),Nat.zero_le (n*w^2)]
  linarith only [le,Few.block_bound s.scale big wp]

end Setup

theorem small_order (small : L ≤ 2^20) (hi : n ≤ L^4) (wl : 16 ≤ w) :
    n ≤ 2*(32*L*w^6)^2 := by
  have h := Nat.pow_le_pow_left wl 6
  have le : L ≤ 32*w^6 := by omega
  have sq := Nat.pow_le_pow_left le 2
  linarith only [hi,Nat.mul_le_mul_right (L^2) sq,Nat.zero_le (L^2*w^12)]

end ModularGame.Many
