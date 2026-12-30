import ModularGame.Reserve.Sizes

/-!
# Comparing reserve budgets with the light and heavy masses
-/
namespace ModularGame.Reserve
open Few

namespace Size
variable {n T w Λ L M F : ℕ} (a : Size n T w Λ L M F)
include a

theorem medium : 512*F ≤ n := by
  have large : 1024 ≤ L^2 := a.tall.trans (Nat.le_self_pow (by decide) _)
  linarith only [a.f_upper,Nat.mul_le_mul_left F large]

theorem seed_lo : n ≤ 256*F*seed n F := by
  have low : 128*F ≤ n := by have := a.medium; omega
  have p := a.fp
  have sp := Nat.div_pos low (by omega : 0 < 128*F)
  have rem := Nat.mod_lt n (show 0 < 128*F by omega)
  have idn := Nat.mod_add_div n (128*F)
  have h := Nat.le_mul_of_pos_right (128*F) sp
  unfold seed
  linarith only [rem,idn,h]

omit a in
theorem seed_hi (n F : ℕ) : 128*F*seed n F ≤ n := Nat.mul_div_le n _

theorem seed_wide : L^2 ≤ 512*seed n F := by
  apply Nat.le_of_mul_le_mul_left _ a.fp
  linarith only [a.seed_lo,a.f_upper]

theorem seed_base : 16*w^10 ≤ seed n F := by
  have le : 8192 ≤ L := by
    have low := Nat.pow_le_pow_left a.wp 2
    have high := (a.logs (show 2 ≤ 200 by decide)).trans a.log_le
    omega
  have ww : w^10 ≤ L := (a.logs (by decide)).trans a.log_le
  have h := Nat.mul_le_mul le ww
  rw [← sq] at h
  have := a.seed_wide
  omega

theorem seed_pos : 0 < seed n F := by
  have low := a.seed_wide
  have p := pow_pos a.lp 2
  omega

theorem start_cap : startHoles F L ≤ n := by
  have h := Nat.le_mul_of_pos_right (startHoles F L) a.lp
  have high := a.initial_denom
  have le := a.medium
  omega

theorem start_width : (startHoles F L)^2 * L ≤ 4*n := by
  have short : 2*spread F L ≤ L := by
    have le := a.vs (j:=1) (by decide)
    rw [pow_one] at le
    have bound := Nat.mul_le_mul_left (spread F L) (show 2 ≤ Λ by have := a.large; omega)
    omega
  have lh : startHoles F L ≤ L^2 := by
    linarith only [a.height,Nat.mul_le_mul_left L short]
  linarith only [Nat.mul_le_mul a.initial_denom lh,a.f_upper]

theorem pool_room : startHoles F L * poolSize F L w ≤ n := by
  have bound : 4*w^5 ≤ L := by
    have inc : 4*w^5 ≤ w^6 := by
      rw [pow_succ' w 5]
      exact Nat.mul_le_mul_right _ (by have := a.wp; omega)
    exact inc.trans ((a.logs (by decide)).trans a.log_le)
  unfold poolSize
  linarith only [Nat.mul_le_mul_left (startHoles F L ^ 2) bound,a.start_width]

theorem acap : blockSize F L w ≤ L := by
  have h := a.vs (j:=1) (by decide)
  rw [pow_one] at h
  exact (Nat.mul_le_mul_left _ (a.logs (by decide))).trans h

theorem a_pos : 0 < blockSize F L w := Nat.mul_pos a.vp (pow_pos a.wp' _)

theorem fee_a : genFee F L w Λ ≤ M*blockSize F L w := by
  have block : Λ^2*w ≤ L := by
    apply (Nat.mul_le_mul_left _ a.w_le).trans
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right a.pos (by decide : 3 ≤ 100)).trans a.wide
  have le : blockCount L Λ * w ≤ M := by
    unfold blockCount
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left L block).trans (by rw [← sq]; exact a.lower)
  unfold genFee
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ le

theorem ma : 256*(M*blockSize F L w) ≤ n := by
  have le : 512*blockSize F L w ≤ L^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by have := a.tall; omega) a.acap
  linarith only [Nat.mul_le_mul_left M le,a.cap]

theorem gen_room : genFee F L w Λ * Λ^46 ≤ L^2 := by
  have low := a.logs (show 51 ≤ 200 by decide)
  unfold genFee blockCount blockSize
  calc
    _ = L * (spread F L * Λ^48 * w^51) := by ring
    _ ≤ L * (spread F L * Λ^48 * Λ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low)
    _ = L * (spread F L * Λ^49) := by ring
    _ ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_left _ a.vslack

theorem gen_le : 1024*genFee F L w Λ ≤ L^2 := by
  have le : 1024 ≤ Λ^46 := a.large.trans (Nat.le_self_pow (by decide) _)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ le).trans a.gen_room

theorem gen_small : blockSize F L w + genFee F L w Λ ≤ F := by
  have floor := a.bottom
  have le := a.gen_le
  have extra := a.acap
  have w := Nat.mul_le_mul_right L a.tall
  rw [← sq] at w
  omega

theorem pool_le : 2*poolSize F L w ≤ genFee F L w Λ := by
  have large : 4*w^5 ≤ Λ^2*w^51 :=
    Nat.mul_le_mul (by have := a.large.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _); omega)
      (Nat.pow_le_pow_right a.wp' (by decide))
  unfold poolSize genFee blockCount blockSize
  linarith only [Nat.mul_le_mul_right (w^5) a.height,
    Nat.mul_le_mul_left (L * spread F L) large]

theorem list_le : listFee F L w ≤ genFee F L w Λ := by
  have big : 4096 ≤ Λ^2 := by
    have := Nat.pow_le_pow_left a.large 2
    omega
  have h : 4096*w ≤ Λ^2*w^51 := Nat.mul_le_mul big (Nat.le_self_pow (by decide) _)
  unfold listFee genFee blockCount blockSize
  linarith only [Nat.mul_le_mul_left (L * spread F L) h]

theorem ignored : 2*(512*spread F L)*(512*spread F L) ≤ genFee F L w Λ := by
  have h1 : 524288 ≤ Λ^2 := by
    have := Nat.pow_le_pow_left a.large 2
    omega
  have h2 := Nat.mul_le_mul h1 (show 1 ≤ w^51 from pow_pos a.wp' _)
  unfold genFee blockCount blockSize
  linarith only [Nat.mul_le_mul_left (L*spread F L) h2,Nat.mul_le_mul_right (spread F L) a.vl]

theorem copies : 3*genFee F L w Λ ≤ L/64 * allowance F L w Λ := by
  have h : L ≤ 128*(L/64) := by have := a.tall; omega
  have sq : 384 ≤ w^2 := (by decide : 384 ≤ 1024).trans
    (a.wp.trans (Nat.le_self_pow (by decide) _))
  unfold genFee blockCount blockSize allowance
  linarith only [Nat.mul_le_mul_right (3*spread F L*Λ^2*w^51) h,
    Nat.mul_le_mul_left (L/64*spread F L*Λ^2*w^51) sq]

theorem limit : allowance F L w Λ * L^2 ≤ F * (Λ^2*w^54) := by
  have tw : 2*w^53 ≤ w^54 := by
    rw [pow_succ' w 53]
    exact Nat.mul_le_mul_right _ (by have := a.wp; omega)
  unfold allowance
  linarith only [Nat.mul_le_mul_right (Λ^2*w^53) a.vhi, Nat.mul_le_mul_left (F*Λ^2) tw]

theorem lm : 1024 * (L*M) ≤ 2*n := by
  linarith only [Nat.mul_le_mul_right (L*M) a.tall,a.cap]

theorem early_mass {b s : ℕ} (le : b ≤ 3*genFee F L w Λ) (few : s ≤ L) :
    8*(b+s*M) ≤ n := by
  have sub := Nat.mul_le_mul_right M few
  have fee := a.fee_a
  have rate := a.ma
  have hl := a.lm
  omega

theorem heavy_mass : 4*(L/64*M) ≤ n := by
  have le : L/64*M ≤ L*M := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have hl := a.lm
  omega

theorem light_mass {q : ℕ} (many : n ≤ 4*q) :
    8*seed n F*F + (genFee F L w Λ + M*blockSize F L w) ≤ q := by
  linarith only [many,seed_hi n F,a.fee_a,a.ma,Nat.zero_le n]

theorem x_room : seed n F + poolSize F L w + genFee F L w Λ ≤ 8*seed n F := by
  have le := a.pool_le
  have gen := a.gen_le
  have wide := a.seed_wide
  omega

theorem proper : M*(512*spread F L) < n := by
  have ul : 2048*spread F L ≤ L^2 := by
    have b : 2*spread F L ≤ L := by
      have c := a.vs (j:=1) (by decide)
      rw [pow_one] at c
      have t := Nat.mul_le_mul_left (spread F L) (show 2 ≤ Λ by have := a.large; omega)
      omega
    linarith only [Nat.mul_le_mul a.tall b]
  linarith only [a.np,a.cap,Nat.mul_le_mul_left M ul]

end Size
end ModularGame.Reserve
