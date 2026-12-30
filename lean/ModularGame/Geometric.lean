import ModularGame.Resolvent
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact partial sums for a geometric number of transitions

After k transitions the probability of stopping is
(J/(J+1))^k / (J+1). The tail in each entry is bounded by the
probability of taking at least t transitions.
-/
open Finset Matrix Filter
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [DecidableEq G] {P : Matrix G G ℝ} {J : ℝ}

def decay (J : ℝ) := J/(J+1)

def series (P : Matrix G G ℝ) (J : ℝ) (t : ℕ) :=
  ∑ k ∈ range t, (decay J ^ k / (J+1)) • (P^k)

theorem decay_nn (jp : 0 ≤ J) : 0 ≤ decay J := by unfold decay; positivity

theorem decay_lt (jp : 0 ≤ J) : decay J < 1 :=
  (div_lt_one (by positivity : 0 < J+1)).mpr (by linarith)

namespace Bi

theorem unit : Bi (1 : Matrix G G ℝ) :=
  ⟨fun i j => by rw [one_apply]; split <;> simp,one_mulVec _,vecMul_one _⟩

theorem power (r : Bi P) (t : ℕ) : Bi (P^t) := by
  induction t with
  | zero => rw [pow_zero]; exact unit
  | succ k ih => rw [pow_succ]; exact ih.product r

omit [DecidableEq G] in
theorem entry (r : Bi P) (i j : G) : P i j ≤ 1 := by
  apply le_trans _ (r.row i).le
  exact single_le_sum (fun k _ => r.nn i k) (mem_univ j)

theorem fixed (r : Bi P) (jp : 0 ≤ J) :
    resolvent P J - decay J • (P * resolvent P J) =
      (1 / (J+1)) • (1 : Matrix G G ℝ) := by
  let A := resolvent P J
  have eq := r.right jp
  rw [op,add_mul,one_mul,smul_mul_assoc,sub_mul,one_mul] at eq
  ext i j
  have h := congrArg (fun M => M i j) eq
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at h
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,decay]
  field_simp
  linarith

theorem telescoping (r : Bi P) (jp : 0 ≤ J) (t : ℕ) :
    series P J t = resolvent P J - decay J ^ t • (P^t * resolvent P J) := by
  induction t with
  | zero => simp [series]
  | succ t ih =>
    have diff := congrArg (fun M => decay J ^ t • (P^t * M)) (r.fixed jp)
    simp only [mul_sub,mul_smul_comm,mul_one,smul_sub,smul_smul,← mul_assoc,
      ← pow_succ,← mul_div_assoc,mul_one] at diff
    unfold series at *
    rw [sum_range_succ,ih,← diff]
    abel

theorem error (r : Bi P) (jp : 0 ≤ J) (t : ℕ) (i j : G) :
    0 ≤ resolvent P J i j - series P J t i j ∧
      resolvent P J i j - series P J t i j ≤ decay J ^ t := by
  rw [r.telescoping jp,Matrix.sub_apply,sub_sub_cancel,Matrix.smul_apply,smul_eq_mul]
  have s := (r.power t).product (r.inverse jp)
  have nn := pow_nonneg (decay_nn jp) t
  exact ⟨mul_nonneg nn (s.nn _ _),mul_le_of_le_one_right nn (s.entry _ _)⟩

theorem geometric (r : Bi P) (jp : 0 ≤ J) (i j : G) :
    Tendsto (fun t => series P J t i j) atTop (nhds (resolvent P J i j)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (decay_nn jp) (decay_lt jp)
  have g : Tendsto (fun t => resolvent P J i j - series P J t i j) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun t => (r.error jp t i j).1) (fun t => (r.error jp t i j).2)
  simpa only [sub_zero,sub_sub_cancel] using
    (tendsto_const_nhds (x:=resolvent P J i j)).sub g

end Bi
end ModularGame.Smooth
