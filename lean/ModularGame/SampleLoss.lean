import ModularGame.WalkCollisions

/-!
# Discarding walks with repeated labels or early visits to holes

All probabilities are exact uniform averages of real indicators.
The unused destinations and the completion are fixed before the
common reflection. Labels are sampled by occurrence index.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Samples
open Smooth

variable {α G J : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  [Fintype J] [DecidableEq J] {j : ℕ}

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem flag_of {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
@[simp] theorem flag_not {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag,h]

theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp

omit [DecidableEq J] in
theorem union (P : J → Prop) : flag (∃ i, P i) ≤ ∑ i, flag (P i) := by
  by_cases ex : ∃ i, P i
  · rw [flag_of ex]
    obtain ⟨i,hi⟩ := ex
    exact (flag_of hi).symm.le.trans (single_le_sum
      (f:=fun i => flag (P i)) (fun _ _ => flag_nn _) (mem_univ i))
  rw [flag_not ex]
  exact sum_nonneg fun _ _ => flag_nn _

omit [Nonempty α] in
theorem one (a : α) : avg (fun z => flag (z = a)) = 1/(Fintype.card α:ℝ) := by
  simp [avg,flag]

theorem repeated (i k : J) :
    avg (fun e : J → α => flag (i ≠ k ∧ e i = e k)) ≤ 1/(Fintype.card α:ℝ) := by
  by_cases eq : i = k
  · subst k
    simp only [ne_eq,not_true_eq_false,false_and,flag_not (not_false),constant]
    positivity
  rw [resample i]
  simp only [Function.update_self,Function.update_of_ne (Ne.symm eq),eq,ne_eq,
    not_false_eq_true,true_and,one,constant,le_refl]

theorem label_loss (J α : Type*) [Fintype α] [Nonempty α] [Fintype J] [DecidableEq J] :
    avg (fun e : J → α => flag (¬ Function.Injective e)) ≤
      (Fintype.card J:ℝ)^2 / Fintype.card α := by
  have line (e : J → α) :
      flag (¬ Function.Injective e) ≤ ∑ i, ∑ k, flag (i ≠ k ∧ e i = e k) := by
    have iff : (¬ Function.Injective e) ↔ ∃ i k, i ≠ k ∧ e i = e k := by
      unfold Function.Injective
      push Not
      simp only [and_comm]
    rw [iff]
    exact (union _).trans (sum_le_sum (fun i _ => union _))
  apply (mono line).trans
  simp only [total]
  apply (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun k _ => repeated (α:=α) (J:=J) i k))).trans_eq
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  ring

def initial (e : Packet α j) (i : Fin j) : Packet α i.val :=
  fun l => e (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) l)

def early (R : Finset G) (σ : Equiv.Perm G) (x : α → G) (u : G) (e : Packet α j) :=
  ∃ i : Fin j, endpoint σ x u i.val (initial e i) ∈ R

omit [Nonempty α] [Fintype α] in
theorem vacancy_loss (R : Finset G) (σ : Equiv.Perm G) (x : α → G) (v : G) (e : Packet α j) :
    avg (fun h => flag (early R σ x (h-v) e)) ≤ j * (R.card/(Fintype.card G:ℝ)) := by
  have eq (i : Fin j) : avg (fun h =>
      flag (endpoint σ x (h-v) i.val (initial e i) ∈ R)) = R.card/(Fintype.card G:ℝ) := by
    let P := (Equiv.subRight v).trans
      (Equiv.ofBijective _ (bijective σ x i.val (initial e i)))
    change avg (fun h => flag (P h ∈ R)) = _
    rw [move P (fun g => flag (g ∈ R))]
    have mask (g : G) : flag (g ∈ R) = (if g ∈ R then 1 else 0 : ℝ) := by
      by_cases hg : g ∈ R <;> simp [flag,hg]
    simp [avg,mask]
  unfold early
  apply (mono (fun h => union (fun i : Fin j =>
    endpoint σ x (h-v) i.val (initial e i) ∈ R))).trans_eq
  simp only [total,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end ModularGame.Samples
