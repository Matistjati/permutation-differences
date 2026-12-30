import ModularGame.WalkRestart
import ModularGame.Support.Moment

/-!
# Uniform bounded sampling and the tail for drawing pairs of holes

Use the smallest power of two covering the requested interval, with
two equiprobable words allowed for a singleton. An accepted integer
has the exact uniform limiting law. The bound on the total number of
raw words allows the next interval to depend on earlier acceptances.
A rejected word is discarded.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Words
open Samples

def width (m : ℕ) := 2^(Nat.log 2 (m-1)+1)

theorem width_bounds {m : ℕ} (pos : 0 < m) : m ≤ width m ∧ width m ≤ 2*m := by
  have large := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m-1)
  unfold width
  refine ⟨by omega,?_⟩
  rw [pow_succ']
  apply Nat.mul_le_mul_left
  by_cases one : m = 1
  · simp [one]
  exact (Nat.pow_log_le_self 2 (show m-1 ≠ 0 by omega)).trans (Nat.sub_le _ _)

def chance (m : ℕ) : ℝ := (m:ℝ)/width m

theorem chance_bounds {m : ℕ} (pos : 0 < m) : 1/2 ≤ chance m ∧ chance m ≤ 1 := by
  obtain ⟨lo,hi⟩ := width_bounds pos
  have den : (0:ℝ) < width m := Nat.cast_pos.mpr (pos.trans_le lo)
  constructor
  · have le : (width m:ℝ) ≤ 2*m := by exact_mod_cast hi
    apply (le_div_iff₀ den).mpr
    linarith
  · exact (div_le_one den).mpr (Nat.cast_le.mpr lo)

theorem one_index {m : ℕ} (i : Fin m) :
    Tendsto (restart (chance m) (1/(width m:ℝ))) atTop (nhds (1/(m:ℝ))) := by
  have pos := Nat.zero_lt_of_lt i.isLt
  have den : (0:ℝ) < width m := Nat.cast_pos.mpr (pos.trans_le (width_bounds pos).1)
  obtain ⟨lo,hi⟩ := chance_bounds pos
  have eq : 1/(width m:ℝ) / chance m = 1/(m:ℝ) := by
    unfold chance
    field_simp
  simpa only [eq] using restart_limit (by linarith : 0 < chance m) hi (1/(width m:ℝ))

theorem single_mean {m : ℕ} (pos : 0 < m) :
    Tendsto (restart (chance m) 1) atTop (nhds (1/chance m)) ∧ 1/chance m ≤ 2 := by
  obtain ⟨lo,hi⟩ := chance_bounds pos
  have cp : 0 < chance m := by linarith
  exact ⟨restart_limit cp hi 1,(div_le_iff₀ cp).mpr (by linarith)⟩

inductive Requests
  | stop
  | choose (m : ℕ) (pos : 0 < m) (after : Fin m → Requests)

inductive Bounded : Requests → ℕ → Prop
  | stop (n : ℕ) : Bounded .stop n
  | choose {m n : ℕ} (pos : 0 < m) {after : Fin m → Requests}
      (children : ∀ i, Bounded (after i) n) :
      Bounded (.choose m pos after) (n+1)

def failure : ℕ → Requests → ℝ
  | _, .stop => 0
  | 0, .choose _ _ _ => 1
  | t+1, .choose m pos after =>
    (1-chance m)*failure t (.choose m pos after) +
      (∑ i, failure t (after i))/(width m:ℝ)
termination_by t _ => t

variable {q : Requests} {n : ℕ}

theorem timeout (all : Bounded q n) (t : ℕ) :
    failure t q ≤ (2:ℝ)^n*(3/4:ℝ)^t := by
  induction t generalizing q n with
  | zero =>
    cases all with
    | stop => simp [failure]
    | @choose _ n _ _ _ =>
      rw [failure,pow_zero,mul_one]
      exact one_le_pow₀ (by norm_num)
  | succ t ih =>
    cases all with
    | stop => rw [failure]; positivity
    | @choose m n pos after children =>
      let v := (2:ℝ)^n*(3/4:ℝ)^t
      have vn : 0 ≤ v := by unfold v; positivity
      have cost := sum_le_sum (s:=univ) (fun i _ => ih (children i))
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cost
      have pass : (∑ i, failure t (after i))/(width m:ℝ) ≤ chance m * v := by
        unfold chance v
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right cost (by positivity)
      obtain ⟨lo,hi⟩ := chance_bounds pos
      have stay := mul_le_mul_of_nonneg_left (ih (.choose pos children)) (sub_nonneg.mpr hi)
      rw [failure]
      apply (add_le_add stay pass).trans
      rw [pow_succ 2, pow_succ (3/4:ℝ)]
      have := mul_le_mul_of_nonneg_right lo vn
      unfold v at *
      linarith only [this]

theorem eight (all : Bounded q (2*n)) : failure (8*n) q ≤ (1/2:ℝ)^n := by
  apply (timeout all _).trans
  rw [pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end ModularGame.Words
