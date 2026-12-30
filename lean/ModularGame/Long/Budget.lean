import ModularGame.Long.Scheme

/-!
# From simultaneous quadratic tests to short integral paths

Every stage of the smoothing scheme charges the same boundary
allowance. This holds for arbitrary nonnegative supplies. In
particular, deletions can only improve the hypotheses.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Flow Flow.Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {D : Finset G} {μ ν f : G → ℝ} {d h Q j k s t r R : ℕ} {tests : List (Stage G)}
  {N P : ℝ} {B C F : ℕ} {supply : G → ℕ}

def Bounded (f : G → ℝ) (N P : ℝ) (Q : ℕ) (tests : List (Stage G)) :=
  ∀ p ∈ tests, energy (applyKernel f p.2) * p.1 ≤ N*P*Q

omit [DecidableEq G] in
theorem apply_nn (nn : ∀ q, 0 ≤ f q) (ker : Kernel s μ) (x : G) : 0 ≤ applyKernel f μ x :=
  sum_nonneg fun y _ => mul_nonneg (nn y) (ker.nn _)

theorem Scheme.bounded {f' : G → ℝ} (a : Scheme D d h j s μ tests)
    (b : Bounded f N P Q tests) (nn : ∀ q, 0 ≤ f' q) (le : ∀ q, f' q ≤ f q) :
    Bounded f' N P Q tests := by
  intro p hp
  have existence : ∃ t, Kernel t p.2 := by
    rcases a.kernels p hp with h|h
    · exact ⟨1,by rw [h.2]; exact point_kernel⟩
    exact ⟨_,h⟩
  obtain ⟨t,ker⟩ := existence
  apply le_trans _ (b p hp)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  apply pow_le_pow_left₀ (apply_nn nn ker x) _ 2
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (le y) (ker.nn _)

theorem step_price {E : ℝ} (sp : 0 < s) (dp : 0 < d) (np : 0 < N) (pp : 0 ≤ P)
    (ep : 0 ≤ E) (growth : t ≤ 2*s) (radius : k*d ≤ h*t) (cap : Q ≤ R*d)
    (pay : E*s ≤ N*P*Q) : 2*k*E ≤ N*(4*h*P*R) := by
  have rad : (k:ℝ)*d ≤ h*(2*(s:ℝ)) := by
    exact_mod_cast radius.trans (Nat.mul_le_mul_left h growth)
  have size : (Q:ℝ) ≤ R*d := by exact_mod_cast cap
  have bound := pay.trans (mul_le_mul_of_nonneg_left size (by positivity))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d*(s:ℝ) by positivity)
  have both := mul_le_mul rad bound (mul_nonneg ep (Nat.cast_nonneg _)) (by positivity)
  linarith only [both]

theorem Scheme.chain (a : Scheme D d h j s μ tests)
    (np : 0 < N) (pp : 0 ≤ P) (nn : ∀ q, 0 ≤ f q) (cap : Q ≤ R*d)
    (b : Bounded f N P Q tests) :
    Chain D N (4*h*P*R) f (applyKernel f μ) j := by
  induction a with
  | start => rw [at_point]; exact .start _
  | @step j k s t μ ν tests prev ker growth rad supp ih =>
    obtain ⟨sp,dp,mem,_,a⟩ := prev.last
    have low : energy (applyKernel f μ) * s ≤ N*P*Q := b (s,μ) (List.mem_cons_of_mem _ mem)
    have pay := step_price sp dp np pp (energy_nn _) growth rad cap low
    rw [← compose]
    exact .step (ih (fun p hp => b p (List.mem_cons_of_mem _ hp))) (apply_nn nn a)
      pay ker.nn ker.mass supp

theorem Scheme.paths (a : Scheme D d h j Q μ tests)
    (np : 0 < N) (pp : 0 ≤ P) (cap : Q ≤ R*d)
    (b : Bounded (fun q => (supply q:ℝ)) N P Q tests)
    (room : (F:ℝ)+N/8 ≤ ∑ q, (supply q:ℝ))
    (sink : 2*(j+1:ℝ)*P ≤ B) (gate : (B:ℝ)+2*j*(j+1:ℝ)*(4*h*P*R) ≤ C)
    (bp : 0 < B) (cp : 0 < C) (σ : Equiv.Perm G) (U : Finset G) :
    ∃ V, Paths supply D U F B C σ V := by
  have run := a.chain np pp (fun q => Nat.cast_nonneg (supply q)) cap b
  have last : energy (applyKernel (fun q => (supply q:ℝ)) μ) ≤ N*P :=
    le_of_mul_le_mul_right (b (Q,μ) a.last.2.2.1) (Nat.cast_pos.mpr a.last.1)
  exact run.paths np (by positivity) last room sink gate bp cp σ U

end ModularGame.Long
