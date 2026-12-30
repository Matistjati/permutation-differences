import ModularGame.Reserve.Reply

/-!
# An explicit budget per element and level

In the large range we reserve time for the preliminary scans, all
generator searches, all list tables, and sampling on every restart.
When T is too small to separate the scales, the fourth-root algorithm
can instead use T Λ²⁵ as its parameter. This shortcut avoids a very
large implicit constant for the entire small range.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve

variable {n T w Λ L M F : ℕ}

def initCap (n L Λ : ℕ) : ℝ := 3*n*L*(Λ:ℝ)^3
def perItem (T Λ : ℕ) : ℝ := T*(Λ:ℝ)^26
def nodeCap (n T Λ : ℕ) : ℝ := n*perItem T Λ

def prepareCost (n L F w Λ : ℕ) :=
  (n + (∑ i ∈ table F L w, (listLength F L i)^3) + n*blockCount L Λ)*w^6

theorem Size.prep (h : Size n T w Λ L M F) :
    (prepareCost n L F w Λ:ℝ) ≤ initCap n L Λ := by
  have work := h.table_work
  have j : 0 < blockCount L Λ := Nat.mul_pos h.lp (pow_pos h.pos _)
  have lower := Nat.le_mul_of_pos_right n j
  have lim : prepareCost n L F w Λ ≤ 3*n*L*Λ^3 := by
    have cap : n + (∑ i ∈ table F L w, (listLength F L i)^3) + n*blockCount L Λ ≤
        3*(n*blockCount L Λ) := by omega
    exact (Nat.mul_le_mul cap (h.logs (by decide : 6 ≤ 200))).trans_eq
      (by unfold blockCount; ring)
  unfold initCap
  exact_mod_cast lim

namespace Base
variable (h : Base n T w Λ L M)
include h

theorem power : 2^79*w^6 ≤ Λ := by
  have huge := (by decide : 2^79 ≤ 1024^8).trans (Nat.pow_le_pow_left h.wp 8)
  exact (Nat.mul_le_mul_right _ huge).trans (by rw [← pow_add]; exact h.logs (by decide))

theorem enough (k : ℕ) (small : k ≤ 5) : n*L*Λ^k ≤ n*L*Λ^5 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos small)

theorem early_cost : earlyPrice n L w ≤ n*L*Λ^5 := by
  have ample := (Nat.mul_le_mul_left (2^79) (Nat.pow_le_pow_right h.wp'
    (show 5 ≤ 6 by decide))).trans h.power
  apply le_trans _ (h.enough 1 (by decide))
  unfold earlyPrice
  rw [pow_one]
  exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul_left (n*L) ample)

theorem heavy_cost : Hierarchy.budget n L w ≤ n*L*Λ^5 := by
  have low : (w+2)^6 ≤ 2^6*w^6 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := h.wp; omega) _
  have ok : 1024*(w+2)^6 ≤ Λ := by
    linarith only [low,h.power,Nat.zero_le (w^6)]
  apply le_trans _ (h.enough 1 (by decide))
  unfold Hierarchy.budget
  rw [pow_one]
  exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul_left (n*L) ok)

theorem target : 32*n*L*Λ^5 ≤ n*(T*Λ^26) := by
  have room : 32 ≤ Λ^11 := (by have := h.large; omega : 32 ≤ Λ).trans
    (Nat.le_self_pow (by decide) _)
  rw [h.len]
  exact le_trans (by ring_nf; exact le_rfl) ((Nat.mul_le_mul_left (n*T*Λ^15) room).trans_eq
    (by ring))

theorem first_line : 2*L*n ≤ n*L*Λ^5 := by
  have large : 2 ≤ Λ^5 := (by have := h.large; omega : 2 ≤ Λ).trans
    (Nat.le_self_pow (by decide) _)
  linarith only [Nat.mul_le_mul_left (n*L) large]

theorem heavy_bound : (Hierarchy.budget n L w:ℝ) ≤ nodeCap n T Λ := by
  unfold nodeCap perItem
  exact_mod_cast h.heavy_cost.trans (by linarith only [h.target,Nat.zero_le (n*L*Λ^5)] : n*L*Λ^5 ≤ n*(T*Λ^26))

theorem direct_bound : directCap n L w + initCap n L Λ ≤ nodeCap n T Λ := by
  have rule : earlyPrice n L w + 2*L*n + 3*n*L*Λ^3 ≤ n*(T*Λ^26) := by
    linarith only [h.early_cost,h.first_line,h.enough 3 (by decide),h.target,Nat.zero_le (n*L*Λ^5)]
  unfold directCap initCap nodeCap perItem
  exact_mod_cast rule

theorem return_bound : returnCap n L Λ + initCap n L Λ ≤ nodeCap n T Λ := by
  have rule : 2*n + Λ^5*n*L + 3*n*L*Λ^3 ≤ n*(T*Λ^26) := by
    linarith only [h.first_line,h.enough 3 (by decide),h.target,Nat.zero_le (n*L*Λ^5),
      Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right 2 h.lp)]
  unfold returnCap finalCap initCap nodeCap perItem
  exact_mod_cast rule

theorem attempt_bound : 4*(initCap n L Λ + attemptCap n L w Λ) ≤ nodeCap n T Λ := by
  have rule : 4*(3*n*L*Λ^3 + (earlyPrice n L w + (blockCount L Λ * (n*Λ) +
      Λ^5*n*L))) ≤ n*(T*Λ^26) := by
    unfold blockCount
    linarith only [h.early_cost,h.enough 3 (by decide),h.target,Nat.zero_le (n*L*Λ^5)]
  unfold initCap attemptCap flightCap finalCap nodeCap perItem
  exact_mod_cast rule

end Base

theorem fourth_pow (lo : n ≤ T^5) (small : T < Λ^100) : n ≤ (T*Λ^25)^4 := by
  apply lo.trans
  rw [pow_succ, mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left _ small.le

theorem fourth_cap (wp : 1024 ≤ w) (base : w^200 ≤ Λ) :
    (↑(2^75*n*(T*Λ^25)*w^6:ℕ):ℝ) ≤ nodeCap n T Λ := by
  have huge := (by decide : 2^75 ≤ 1024^8).trans (Nat.pow_le_pow_left wp 8)
  have pay : 2^75*w^6 ≤ Λ := (Nat.mul_le_mul_right _ huge).trans
    (by rw [← pow_add]; exact (Nat.pow_le_pow_right (by omega : 0 < w)
      (by decide : 8+6 ≤ 200)).trans base)
  have rule : 2^75*n*(T*Λ^25)*w^6 ≤ n*(T*Λ^26) := by
    linarith only [Nat.mul_le_mul_left (n*T*Λ^25) pay]
  unfold nodeCap perItem
  exact_mod_cast rule

end ModularGame.Reserve
