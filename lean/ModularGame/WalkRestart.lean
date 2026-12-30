import ModularGame.WalkTrial
import ModularGame.Flips

/-!
# Restarting from the same matching with independent fresh draws

A trial pays for its reversals, label packets, and a full allowance for
the final path operations even in case of failure. Restart averages the
same trial from the original matching each time.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Samples

variable {α G I : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [AddCommGroup G] [Fintype G]
  {p b : ℝ} {M : Matching I G} {x : I → G} {X : Finset I}
  {w j Q C d r : ℕ}

theorem avg_le_one (f : α → ℝ) (high : ∀ a, f a ≤ 1) : avg f ≤ 1 :=
  (mono high).trans_eq (constant _)

theorem pack_le_one (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (r : ℕ) :
    packRate E H L C r ≤ 1 := by
  let S := E ×ˢ H
  have high (q : G×G) (_ : q ∈ S) : orderRate E H L C r (q.1+q.2) ≤ 1 := by
    refine avg_le_one _ ?_
    intro π
    unfold flag
    split <;> norm_num
  have sum := sum_le_sum high
  rw [sum_const,nsmul_eq_mul,mul_one] at sum
  have card : (S.card:ℝ) = E.card*H.card := by simp [S]
  rw [packRate,← card]
  by_cases pos : 0 < (S.card:ℝ)
  · exact (div_le_one pos).mpr sum
  rw [le_antisymm (not_lt.mp pos) (Nat.cast_nonneg _),div_zero]
  norm_num

def restart (p b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => b + (1-p)*restart p b k

theorem restart_eq (hp : 0 < p) (b : ℝ) (k : ℕ) :
    restart p b k = (1-(1-p)^k)*(b/p) := by
  induction k with
  | zero => simp [restart]
  | succ k ih =>
    rw [restart,ih,pow_succ]
    field_simp
    ring

theorem restart_limit (hp : 0 < p) (le : p ≤ 1) (b : ℝ) :
    Tendsto (restart p b) atTop (nhds (b/p)) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr le)
    (show 1-p < 1 by linarith)
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub decay).mul
    (tendsto_const_nhds (x:=b/p))
  simpa only [sub_zero,one_mul,funext (restart_eq hp b)] using lim

theorem restart_success (hp : 0 < p) (le : p ≤ 1) :
    Tendsto (restart p p) atTop (nhds 1) := by
  simpa only [div_self hp.ne'] using restart_limit hp le p

def charge (x : I → G) (M : Matching I G) (Q j w : ℕ) :=
  Mixing.cost x (Few.steps M.holes.card w) M +
    ((M.holes.card*Q*(j+1):ℕ):ℝ) + 3*Fintype.card G

theorem charge_bound (ok : M.Valid x) (mp : 0 < M.holes.card) (wp : 0 < w)
    (size : M.holes.card*Q*(j+1) ≤ 17*Fintype.card G*w) :
    charge x M Q j w ≤ 36*(Fintype.card G:ℝ)*w := by
  have draws : ((M.holes.card*Q*(j+1):ℕ):ℝ) ≤ 17*(Fintype.card G:ℝ)*w := by
    exact_mod_cast size
  have final : (Fintype.card G:ℝ) ≤ (Fintype.card G:ℝ)*w := by
    exact_mod_cast Nat.le_mul_of_pos_right (Fintype.card G) wp
  unfold charge
  linarith only [Few.flip_work ok mp w,draws,final]

variable [DecidableEq I] [Nonempty ↥X]

theorem Policy.rate_le_one (a : Policy x X Q j) (C d r : ℕ) (M : Matching I G) :
    a.rate C d r M ≤ 1 := by
  apply avg_le_one
  intro h
  apply avg_le_one
  intro z
  unfold score
  split
  · exact pack_le_one _ _ _ _ _
  norm_num

theorem Policy.probability (a : Policy x X Q j) (ok : M.Valid x)
    (mp : 0 < M.holes.card) (C d r k : ℕ) :
    Mixing.forecast x (a.rate C d r) k M ≤ 1 :=
  (Mixing.forecast_mono x (a.rate_le_one C d r) M k).trans_eq (Append.forecast_const ok mp 1 k)

theorem Policy.retry [Fintype I] (a : Policy x X Q j) (ok : M.Valid x)
    (dis : Disjoint M.used X) (c : Conditions x X M.holes.card w Q j C d r)
    (size : M.holes.card*Q*(j+1) ≤ 17*Fintype.card G*w) :
    let p := Mixing.forecast x (a.rate C d r) (Few.steps M.holes.card w) M
    let b := charge x M Q j w
    105/512 ≤ p ∧ p ≤ 1 ∧ Tendsto (restart p p) atTop (nhds 1) ∧
      Tendsto (restart p b) atTop (nhds (b/p)) ∧ b/p ≤ 180*(Fintype.card G:ℝ)*w := by
  intro p b
  have lower : 105/512 ≤ p := a.success ok dis c
  have upper : p ≤ 1 := a.probability ok c.mp _ _ _ _
  have pos : 0 < p := by linarith only [lower]
  refine ⟨lower,upper,restart_success pos upper,restart_limit pos upper b,?_⟩
  have wp := c.lo
  have high : b ≤ 36*(Fintype.card G:ℝ)*w := charge_bound ok c.mp (by omega) size
  rw [div_le_iff₀ pos]
  have low : 1/5 ≤ p := by linarith only [lower]
  linarith only [high,mul_le_mul_of_nonneg_left low
    (show 0 ≤ (Fintype.card G:ℝ)*w by positivity)]

end ModularGame.Samples
