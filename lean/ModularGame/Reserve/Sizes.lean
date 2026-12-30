import ModularGame.Scales

/-!
# Finite numerical assumptions for the fifth-root construction

The scale Λ will be a sufficiently large fixed power of the logarithm.
The comparisons below are pointwise. They do not suppress constants
in the reserve sizes or round fractional parameters down by default.
-/
namespace ModularGame.Reserve
open Few

structure Base (n T w Λ L M : ℕ) : Prop where
  lo : n ≤ T^5
  hi : T^5 ≤ 32*n
  wp : 1024 ≤ w
  big : n < 2^w
  base : w^200 ≤ Λ
  room : Λ^100 ≤ T
  len : L = T*Λ^10
  cut : M = n ⌈/⌉ L^2

structure Size (n T w Λ L M F : ℕ) : Prop extends Base n T w Λ L M where
  bottom : L^2 ≤ F
  top : F ≤ M

def spread (F L : ℕ) := F ⌈/⌉ L^2
def startHoles (F L : ℕ) := max (2*L) (F ⌈/⌉ L)
def seed (n F : ℕ) := n / (128*F)
def blockCount (L Λ : ℕ) := L*Λ^2
def blockSize (F L w : ℕ) := spread F L * w^50
def poolSize (F L w : ℕ) := startHoles F L * w^5
def allowance (F L w Λ : ℕ) := spread F L * Λ^2 * w^53
def genFee (F L w Λ : ℕ) := blockCount L Λ * (w * blockSize F L w)
def listFee (F L w : ℕ) := 4096*L*spread F L*w

variable {n T w Λ L M F : ℕ}

namespace Base
variable (a : Base n T w Λ L M)
include a

theorem wp' : 0 < w := by have := a.wp; omega

theorem logs {i : ℕ} (le : i ≤ 200) : w^i ≤ Λ :=
  (Nat.pow_le_pow_right a.wp' le).trans a.base

theorem w_le : w ≤ Λ := (Nat.le_self_pow (by decide : 200 ≠ 0) w).trans a.base
theorem large : 1024 ≤ Λ := a.wp.trans a.w_le
theorem pos : 0 < Λ := a.wp'.trans_le a.w_le

theorem wide : Λ^100 ≤ L :=
  a.room.trans (by rw [a.len]; exact Nat.le_mul_of_pos_right _ (pow_pos a.pos _))

theorem log_le : Λ ≤ L :=
  (Nat.le_self_pow (by decide : 100 ≠ 0) Λ).trans a.wide

theorem lp : 0 < L := a.pos.trans_le a.log_le
theorem tall : 1024 ≤ L := a.large.trans a.log_le

theorem fourth : 16*L^4 ≤ n := by
  have huge : 512 ≤ Λ^60 := (by have := a.large; omega : 512 ≤ Λ).trans
    (Nat.le_self_pow (by decide) _)
  have lim : 512*Λ^40 ≤ T :=
    (Nat.mul_le_mul_right _ huge).trans (by rw [← pow_add]; exact a.room)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32)
  calc
    _ = T^4*(512*Λ^40) := by rw [a.len]; ring
    _ ≤ T^4*T := Nat.mul_le_mul_left _ lim
    _ = T^5 := by ring
    _ ≤ _ := a.hi

theorem fifth : n*Λ^50 ≤ L^5 :=
  (Nat.mul_le_mul_right _ a.lo).trans_eq (by rw [a.len]; ring)

theorem power_le {i : ℕ} (le : i ≤ 4) : L^i ≤ n := by
  have h := a.fourth
  exact (Nat.pow_le_pow_right a.lp le).trans (by omega)

theorem np : 0 < n := by change 1 ≤ n; simpa using a.power_le (i:=0) (by decide)
theorem ln : L ≤ n := by simpa using a.power_le (i:=1) (by decide)

theorem cutoff : n ≤ M*L^2 := by rw [a.cut]; exact ceil_lower (pow_pos a.lp _) _

theorem cap : M*L^2 ≤ 2*n := by
  rw [a.cut]
  exact (ceil_upper n _).trans (by have := a.power_le (i:=2) (by decide); omega)

theorem lower : L^2 ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos a.lp 2)
  rw [← pow_add]
  exact (a.power_le le_rfl).trans a.cutoff

theorem mp : 0 < M := (pow_pos a.lp _).trans_le a.lower

theorem sparse : M*Λ^50 ≤ 2*L^3 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos a.lp 2)
  linarith only [Nat.mul_le_mul_right (Λ^50) a.cap,a.fifth]

end Base

namespace Size
variable (a : Size n T w Λ L M F)
include a

theorem fp : 0 < F := (pow_pos a.lp _).trans_le a.bottom
theorem vp : 0 < spread F L := ceil_pos (pow_pos a.lp _) a.fp
theorem vlo : F ≤ spread F L * L^2 := ceil_lower (pow_pos a.lp _) _

theorem vhi : spread F L * L^2 ≤ 2*F :=
  (ceil_upper _ _).trans (by have := a.bottom; omega)

theorem vwide : spread F L * Λ^50 ≤ 4*L := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos a.lp 2)
  linarith only [Nat.mul_le_mul_right (Λ^50) a.vhi,
    Nat.mul_le_mul_right (Λ^50) a.top,a.sparse]

theorem vslack : spread F L * Λ^49 ≤ L := by
  apply Nat.le_of_mul_le_mul_right _ a.pos
  have four : 4 ≤ Λ := by have := a.large; omega
  rw [mul_assoc,← pow_succ]
  exact a.vwide.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ four)

theorem vs {j : ℕ} (h : j ≤ 49) : spread F L * Λ^j ≤ L :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.pos h)).trans a.vslack

theorem vl : spread F L ≤ L := by simpa using a.vs (j:=0) (by decide)

theorem f_upper : F * L^2 ≤ 2*n := (Nat.mul_le_mul_right _ a.top).trans a.cap

omit a in
theorem initial_floor : 2*L ≤ startHoles F L := le_max_left _ _

theorem initial_num : F ≤ startHoles F L * L :=
  (ceil_lower a.lp _).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem initial_denom : startHoles F L * L ≤ 2*F := by
  unfold startHoles
  rw [← max_mul_mul_right]
  have low := a.bottom
  have le : L ≤ F := (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans low
  exact max_le (by linarith only [low]) ((ceil_upper F L).trans (by omega))

theorem height : startHoles F L ≤ 2*L*spread F L := by
  apply Nat.le_of_mul_le_mul_right _ a.lp
  linarith only [a.initial_denom,a.vlo]

end Size
end ModularGame.Reserve
