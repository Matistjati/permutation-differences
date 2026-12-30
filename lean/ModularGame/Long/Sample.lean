import ModularGame.Long.Boundary
import ModularGame.WalkCollisions

/-!
# Second moments for weighted visits from reflected starts

One independent draw at each index contributes a weight between
zero and one to each vertex. It can contribute to many vertices.
This handles both smoothed endpoints and visits on disjoint lists.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {α G J : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [Fintype J] [DecidableEq J]

def realized (f : J → α → ℝ) (x : J → α) := ∑ i, f i (x i)

theorem weighted_pair (f : J → α → ℝ) (lo : ∀ i u, 0 ≤ f i u)
    (hi : ∀ i u, f i u ≤ 1) (i j : J) :
    avg (fun x : J → α => f i (x i) * f j (x j)) ≤
      avg (f i) * avg (f j) + (if i=j then avg (f i) else 0) := by
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl,single i (fun u => f i u * f i u)]
    exact (mono (fun u => mul_le_of_le_one_right (lo i u) (hi i u))).trans
      (le_add_of_nonneg_left (mul_self_nonneg _))
  rw [ite_eq_right eq,add_zero]
  exact (distinct eq _ _).le

theorem weighted_second (f : J → α → ℝ) (lo : ∀ i u, 0 ≤ f i u)
    (hi : ∀ i u, f i u ≤ 1) :
    avg (fun x => (realized f x)^2) ≤ (∑ i, avg (f i))^2 + ∑ i, avg (f i) := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => weighted_pair f lo hi i j))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul] at h
  simp only [sum_mul,mul_sum] at h
  simp only [realized,sq,sum_mul,mul_sum,total]
  rw [sum_comm]
  exact h

def weights (f : J → α → G → ℝ) (x : J → α) (w : G) := ∑ i, f i (x i) w

def mean (f : J → α → G → ℝ) (w : G) := ∑ i, avg (fun u => f i u w)

omit [DecidableEq G] in
theorem weighted_energy (f : J → α → G → ℝ) (lo : ∀ i u w, 0 ≤ f i u w)
    (hi : ∀ i u w, f i u w ≤ 1) {a : ℝ} (mass : ∀ i u, ∑ w, f i u w ≤ a) :
    avg (fun x => energy (weights f x)) ≤ energy (mean f) + Fintype.card J * a := by
  have h := sum_le_sum (s:=univ) (fun w _ => weighted_second (fun i u => f i u w)
    (fun i u => lo i u w) (fun i u => hi i u w))
  rw [sum_add_distrib] at h
  unfold energy weights mean
  rw [total]
  apply h.trans
  apply add_le_add le_rfl
  rw [sum_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ =>
      (total (f i)).symm.le.trans ((mono (mass i)).trans_eq (constant a)))

variable [AddCommGroup G] {R : Finset G} {Q : ℕ} {a b B η : ℝ}

def matrix (f : G → α → G → ℝ) : Matrix G G ℝ :=
  Matrix.of (fun t w => avg (fun u => f t u w))

def sample (R : Finset G) (Q : ℕ) (f : G → α → G → ℝ) (h : G)
    (i : Index R Q) : α → G → ℝ :=
  f (h-i.1.val)

omit [Nonempty α] in
theorem expected (R : Finset G) (Q : ℕ) (f : G → α → G → ℝ) (h w : G) :
    mean (sample R Q f h) w = Q * started R (matrix f) h w := by
  rw [mean,Fintype.sum_prod_type,reflected_row]
  simp only [sample,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  exact congrArg ((Q:ℝ) * ·) (sum_coe_sort R fun z => matrix f (h-z) w)

theorem reflected (f : G → α → G → ℝ) (lo : ∀ i u w, 0 ≤ f i u w)
    (hi : ∀ i u w, f i u w ≤ 1) (mass : ∀ i u, ∑ w, f i u w ≤ a)
    (col : ∀ w, ∑ i, matrix f i w ≤ b)
    (row : ∀ i, quad ((matrix f).row i) ≤ η)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum R χ‖^2 ≤ B) (bp : 0 ≤ B) (Q : ℕ) :
    avg (fun h => avg (fun x => energy (weights (sample R Q f h) x))) ≤
      Q^2 * (R.card^2/(Fintype.card G:ℝ)*b^2 + B*η) + R.card * Q * a := by
  have line (h : G) :
      avg (fun x => energy (weights (sample R Q f h) x)) ≤
        Q^2 * quad (started R (matrix f) h) + R.card * Q * a := by
    apply (weighted_energy (sample R Q f h) (fun _ => lo _) (fun _ => hi _) (fun _ => mass _)).trans_eq
    simp only [energy,quad_sum,expected,mul_pow,← mul_sum,Index,Fintype.card_prod,
      Fintype.card_coe,Fintype.card_fin,Nat.cast_mul]
  have nn (i w : G) : 0 ≤ matrix f i w :=
    div_nonneg (sum_nonneg (fun u _ => lo i u w)) (by positivity)
  have bound := mono line
  rw [Samples.add,Samples.constant,Samples.scale] at bound
  exact bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (virtual_energy flat bp nn col row) (by positivity)) _)

end ModularGame.Long
