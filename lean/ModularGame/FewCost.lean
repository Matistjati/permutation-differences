import ModularGame.Concentration

/-!
# Explicit bounds on the counted work

The estimates collect prefix charges, batch preparation lookups,
temporary-index correction and final insertion costs. The number of
successful batches is kept separately from their preparation charge.
-/
namespace ModularGame.Few

variable {n L u B w i k z t c : ℕ}

theorem exceptional (up : 0 < u) (wp : 0 < w) :
    exceptionCap u w ≤ 214*u*w^12 := by
  have a := Nat.mul_le_mul_left u (Nat.pow_le_pow_right wp (by decide : 11 ≤ 12))
  have b := Nat.mul_le_mul_left u (show 1 ≤ w^12 from pow_pos wp _)
  have d := Nat.mul_le_mul_left u (show w ≤ w^12 from Nat.le_self_pow (by decide) _)
  have e := Nat.mul_le_mul_right w up
  unfold exceptionCap outside reserveCap budget
  linarith

theorem fallback_cap (s : Stage n L u u) (wp : 0 < w) (small : n ≤ 6*exceptionCap u w) :
    n ≤ 2*(32*L*w^6)^2 := by
  have a := exceptional s.mp wp
  have b := Nat.mul_le_mul_right (w^12) s.upper
  linarith

theorem exchange_bound (s : Stage n L u u) (wp : 0 < w)
    (bound : B ≤ exceptionCap u w) (work : t*L ≤ 2*(n*(3*B+2*u))*w) :
    t ≤ 1288*n*L*w^13 := by
  have le : 3*B+2*u ≤ 644*L^2*w^12 := by
    have a := Nat.mul_le_mul_right (w^12) s.upper
    have b := Nat.mul_le_mul_left u (show 1 ≤ w^12 from pow_pos wp _)
    linarith [exceptional s.mp wp]
  apply Nat.le_of_mul_le_mul_right _ s.lp
  linarith [Nat.mul_le_mul_left (n*w) le]

theorem batch_bounds (wp : 0 < w)
    (count : k ≤ 2*(factor w*L)*w) (work : z ≤ k*(64*n*w)) :
    k ≤ 2^115*L*w^11 ∧ z ≤ 2^121*n*L*w^13 := by
  have a : k ≤ 2^115*L*w^11 := by unfold factor at count; linarith
  have b := Nat.mul_le_mul_right (64*n*w) a
  have d := Nat.mul_le_mul_left (n*L) (Nat.pow_le_pow_right wp (by decide : 12 ≤ 13))
  exact ⟨a,by linarith⟩

theorem Stage.simple (s : Stage n L u u) (wp : 0 < w) :
    n ≤ n*L ∧ n*L ≤ n*L*w ∧ n*L*w ≤ n*L*w^13 := by
  exact ⟨Nat.le_mul_of_pos_right _ s.lp,Nat.le_mul_of_pos_right _ wp,
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)⟩

theorem direct_bound (s : Stage n L u u) (big : n < 2^w) (wp : 0 < w) :
    directCost n L ≤ 2700*n*L*w^13 := by
  obtain ⟨a,b,c⟩ := s.simple wp
  have le : 2*L+1 ≤ 3*L := by have := s.lp; omega
  have p := Nat.pow_le_pow_left le 4
  have d : Blend.depth n ≤ w := Nat.log_lt_of_lt_pow s.np.ne' big
  have miss := Nat.mul_le_mul_right n (Nat.mul_le_mul le d)
  unfold directCost Blend.repairCost Blend.cost Blend.maximumMissed
  linarith [s.root,Nat.mul_le_mul_left n le]

theorem block_bound (s : Stage n L u u) (big : n < 2^w) (wp : 0 < w) :
    Block.totalCost n L 1 w ≤ 17000*n*L*w^13 := by
  obtain ⟨a,b,c⟩ := s.simple wp
  have d : Blend.depth n ≤ w := Nat.log_lt_of_lt_pow s.np.ne' big
  have miss := Nat.mul_le_mul_left (n*L) d
  have two := Nat.mul_le_mul a (Nat.pow_le_pow_right wp (by decide : 2 ≤ 13))
  have three := Nat.mul_le_mul_left (n*L) (Nat.pow_le_pow_right wp (by decide : 3 ≤ 13))
  unfold Block.totalCost Block.initialCost Block.unitCost
    Blend.repairCost Blend.cost Blend.maximumMissed
  linarith [s.root]

theorem combined (s : Stage n L u u) (wp : 0 < w)
    (prefixCost : i ≤ 17000*n*L*w^13) (work : z ≤ 2^121*n*L*w^13)
    (exchange : t ≤ 1288*n*L*w^13) (last : c ≤ 2*L*n) :
    i+z+t+c ≤ 2^122*n*L*w^13 := by
  obtain ⟨a,b,d⟩ := s.simple wp
  linarith

end ModularGame.Few
