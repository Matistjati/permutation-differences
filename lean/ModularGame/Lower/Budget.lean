import ModularGame.Lower.Drift

/-!
# An explicit budget for coupling errors

Let m denote the current number of holes. The potential assigned to
one unclean gap is 1024 m³²/n³¹. While the logarithmic lower bound is
positive, this pays for the worst clipped cost of an exception. Its
decrease also pays for the expected number of new unclean gaps.
-/
noncomputable section
namespace ModularGame.Lower.Binary

def bank (n m : ℝ) := 1024*m^32/n^31
def score (n m : ℝ) := 33*Real.log (m-1) - 32*Real.log n
def rate : ℝ := beta/128

variable {n m : ℝ}

theorem rate_pos : 0 < rate := div_pos beta_pos (by norm_num)
theorem rate_small : rate * (33*32768) ≤ 1 := by norm_num [rate,beta]

theorem bank_nonneg (pn : 0 < n) (m : ℝ) : 0 ≤ bank n m := by unfold bank; positivity

theorem bank_grow (pn : 0 < n) (pm : 1 < m) :
    bank n (m-1) * (1+32/m) ≤ bank n m := by
  have p : 0 < m-1 := by linarith
  have le : 1+32/m ≤ (m/(m-1))^32 := by
    have q := one_add_mul_le_pow (by have := one_div_pos.mpr p; linarith : -2 ≤ 1/(m-1)) 32
    have e : 1+1/(m-1) = m/(m-1) := by field_simp; ring
    rw [e] at q
    norm_num at q
    refine le_trans (add_le_add le_rfl ?_) q
    rw [← mul_one_div,← one_div (m-1)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le p (by linarith)) (by norm_num)
  refine (mul_le_mul_of_nonneg_left le (bank_nonneg pn _)).trans_eq ?_
  unfold bank
  rw [div_pow]
  field_simp

theorem bank_covers (pn : 0 < n) (pm : 1 < m) (live : 0 < score n m) :
    4*cap n m ≤ bank n (m-1) := by
  have p : 0 < m-1 := by linarith
  have q : 0 < m := by linarith
  have pow : n^32 ≤ (m-1)^33 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    unfold score at live
    norm_num
    linarith
  have next : (m-1)^33 ≤ (m-1)^32*m := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold bank cap
  field_simp
  nlinarith [pow.trans next]

theorem score_step (pn : 0 < n) (hm : 4 ≤ m) :
    rate*n*score n m ≤ rate*n*score n (m-1) + beta*n/m := by
  have p : 0 < m-1 := by linarith
  have q : 0 < m-1-1 := by linarith
  have pm : 0 < m := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne'] at log
  have le : 33*((m-1)/(m-1-1)-1) ≤ 128/m := by
    field_simp
    linarith
  have step : score n m - score n (m-1) ≤ 128/m := by unfold score; linarith
  have r := mul_le_mul_of_nonneg_left step (mul_pos rate_pos pn).le
  have e : rate*n*(128/m) = beta*n/m := by unfold rate; ring
  linarith

theorem score_initial (hn : 2 ≤ n) : Real.log n - 33 ≤ score n n := by
  have p : 0 < n-1 := by linarith
  have q : 0 < n := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos q p)
  rw [Real.log_div q.ne' p.ne'] at log
  have le : n/(n-1) ≤ 2 := (div_le_iff₀ p).mpr (by linarith)
  unfold score
  linarith

theorem score_small (hn : 1 ≤ n) (hm : 1 ≤ m) (few : m ≤ 32768 ∨ score n m ≤ 0) :
    rate*n*score n m ≤ n := by
  have p := rate_pos
  have pn : 0 < n := by linarith
  have le : score n m ≤ 33*32768 := by
    rcases few with h|h
    · have r : Real.log (m-1) ≤ 32768 := by
        rcases eq_or_lt_of_le hm with e|e
        · rw [← e,sub_self,Real.log_zero]; norm_num
        · exact (Real.log_le_sub_one_of_pos (sub_pos.mpr e)).trans (by linarith)
      unfold score
      linarith [Real.log_nonneg hn]
    · linarith
  have t := (mul_le_mul_of_nonneg_left le p.le).trans rate_small
  nlinarith [mul_le_mul_of_nonneg_right t pn.le]

end ModularGame.Lower.Binary
