import ModularGame.Long.Smoothed
import ModularGame.WalkSuccess

/-!
# All smoothing tests pass jointly with probability at least 7/8
-/
open Finset Matrix
open scoped Classical
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {D U : Finset G} {μ : G → ℝ} {s k j d r Q : ℕ} {B η K : ℝ} {tests : List (Flow.Stage G)}

def limit (r : ℕ) (K η : ℝ) := 8*(r+1:ℝ)*(2+K*η)

theorem normalized {m n q s : ℝ} (mp : 0 ≤ m) (np : 0 < n) (sp : 0 < s)
    (sq : s ≤ q) (cap : m*q ≤ n) (bound : B ≤ m*K) (ep : 0 ≤ η) :
    (q^2 * (m^2/n + B*(η/s)) + m*q) * s ≤ m*q*(2+K*η)*q := by
  have qp := sp.trans_le sq
  have low : (m^2/n)*s ≤ m := by
    rw [div_mul_eq_mul_div,div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left sq mp).trans cap) mp]
  have hi : (m^2/n + B*(η/s))*s ≤ m + m*K*η := by
    rw [add_mul,mul_assoc B,div_mul_cancel₀ _ sp.ne']
    exact add_le_add low (mul_le_mul_of_nonneg_right bound ep)
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg q),
    mul_le_mul_of_nonneg_left sq (mul_nonneg mp qp.le)]

def totalTest (f : G → ℝ) (tests : List (Flow.Stage G)) :=
  ∑ p : ↥tests.toFinset, energy (applyKernel f p.val.2) * p.val.1

omit [DecidableEq G] in
theorem totalTest_nn (f : G → ℝ) (tests : List (Flow.Stage G)) : 0 ≤ totalTest f tests :=
  sum_nonneg fun _ _ => mul_nonneg (energy_nn _) (Nat.cast_nonneg _)

omit [DecidableEq G] in
theorem bounded_of_total {N P : ℝ} {f : G → ℝ}
    (b : totalTest f tests ≤ N*P*Q) : Bounded f N P Q tests := by
  intro p hp
  let v : ↥tests.toFinset := ⟨p,List.mem_toFinset.mpr hp⟩
  exact (single_le_sum (f:=fun i : ↥tests.toFinset =>
    energy (applyKernel f i.val.2) * (i.val.1:ℝ))
    (fun _ _ => mul_nonneg (energy_nn _) (Nat.cast_nonneg _)) (mem_univ v)).trans b

theorem Scheme.expected (a : Scheme D d k r Q μ tests)
    (small : ∀ p ∈ tests, p.1 ≤ Q) (x : α → G) (σ : Equiv.Perm G)
    (base : ∀ t, quad ((short (law x) σ j).row t) * d ≤ η)
    (ep : 1 ≤ η) (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ B)
    (bp : 0 ≤ B) (bound : B ≤ U.card*K) (cap : U.card*Q ≤ Fintype.card G) :
    avg (fun h => avg (fun z =>
      totalTest (counts (walks U Q j σ x h) z) tests)) ≤
      U.card*(Q:ℝ)*limit r K η*Q/8 := by
  let V := ↥tests.toFinset
  let val (p : V) (h : G) (z : Draws α U Q j) :=
    energy (applyKernel (counts (walks U Q j σ x h) z) p.val.2)
  have line (p : V) (_ : p ∈ univ) :
      avg (fun h => avg (fun z => val p h z * p.val.1)) ≤
        U.card*(Q:ℝ)*(2+K*η)*Q := by
    have mem := List.mem_toFinset.mp p.property
    have test := a.kernels p.val mem
    have sp : 0 < p.val.1 := by
      rcases test with h|h
      · rw [h.1]; exact a.last.2.1
      exact h.pos
    simp only [Samples.right]
    exact (mul_le_mul_of_nonneg_right
      (smoothed x σ base a.last.2.1 ep test flat bp Q) (Nat.cast_nonneg _)).trans
      (normalized (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr sp)
        (Nat.cast_le.mpr (small _ mem)) (by exact_mod_cast cap) bound (by linarith))
  unfold totalTest
  simp only [Samples.total]
  apply (sum_le_sum line).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have count : (Fintype.card V:ℝ) ≤ (r:ℝ)+1 := by
    have b : Fintype.card V ≤ r+1 := by
      unfold V
      rw [Fintype.card_coe]
      exact (List.toFinset_card_le tests).trans_eq a.length
    exact_mod_cast b
  have pos : 0 ≤ (U.card:ℝ)*Q*(2+K*η)*Q := by
    have := bp.trans bound
    have nn : 0 ≤ (U.card:ℝ)*K*η*Q*Q :=
      mul_nonneg (mul_nonneg (mul_nonneg this (by linarith)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith only [nn,show 0 ≤ (U.card:ℝ)*Q*Q by positivity]
  unfold limit
  exact (mul_le_mul_of_nonneg_right count pos).trans_eq (by ring)

theorem Scheme.tail (a : Scheme D d k r Q μ tests)
    (small : ∀ p ∈ tests, p.1 ≤ Q) (x : α → G) (σ : Equiv.Perm G)
    (base : ∀ t, quad ((short (law x) σ j).row t) * d ≤ η)
    (ep : 1 ≤ η) (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ B)
    (bp : 0 ≤ B) (bound : B ≤ U.card*K) (cap : U.card*Q ≤ Fintype.card G)
    (up : 0 < U.card) :
    avg (fun h => avg (fun z => flag (¬ Bounded (counts (walks U Q j σ x h) z)
      (U.card*(Q:ℝ)) (limit r K η) Q tests))) ≤ 1/8 := by
  let T (h : G) (z : Draws α U Q j) := totalTest (counts (walks U Q j σ x h) z) tests
  have kp := nonneg_of_mul_nonneg_right (bp.trans bound) (Nat.cast_pos.mpr up)
  have qp := a.last.1
  have h := a.expected small x σ base ep flat bp bound cap
  have pos : 0 < (U.card:ℝ)*Q*limit r K η*Q := by unfold limit; positivity
  apply le_trans _ (two_markov T (fun _ _ => totalTest_nn _ _) pos h)
  apply mono
  intro u
  apply mono
  intro z
  by_cases b : T u z ≤ (U.card:ℝ)*Q*limit r K η*Q
  · rw [flag_not (not_not.mpr (bounded_of_total b))]
    exact flag_nn _
  rw [flag_of (lt_of_not_ge b)]
  unfold flag
  split <;> norm_num

end ModularGame.Long
