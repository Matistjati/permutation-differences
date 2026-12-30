import ModularGame.Transition

/-!
# Translation costs on a ball of differences

A set of labels whose translates of a test function lie within one
fixed squared distance of a common center yields a quadratic cost
bound at every radius.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] {u v z : G → ℝ} {a b C : ℝ} {k : ℕ}

theorem cauchy (u v : G → ℝ) : (u ⬝ᵥ v)^2 ≤ quad u * quad v := by
  rw [quad_sum,quad_sum]
  exact sum_mul_sq_le_sq_mul_sq _ u v

theorem triangle (ap : 0 ≤ a) (bp : 0 ≤ b) (cp : 0 ≤ C)
    (hu : quad u ≤ a^2*C) (hv : quad v ≤ b^2*C) :
    quad (u+v) ≤ (a+b)^2*C := by
  have sq : (u ⬝ᵥ v)^2 ≤ (a*b*C)^2 :=
    (cauchy u v).trans ((mul_le_mul hu hv (quad_nn v) (by positivity)).trans_eq (by ring))
  have cross := (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by rw [sq_abs]; exact sq : |u ⬝ᵥ v|^2 ≤ (a*b*C)^2))
  rw [quad,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]
  unfold quad at hu hv
  linarith only [hu,hv,cross]

theorem diff (hu : quad (u-z) ≤ C) (hv : quad (v-z) ≤ C) :
    quad (u-v) ≤ 4*C := by
  have eq : quad (z-v) = quad (v-z) := by
    rw [← neg_sub,quad,neg_dotProduct,dotProduct_neg,neg_neg]
    rfl
  rw [show u-v = u-z+(z-v) by abel]
  have h := triangle (a:=1) (b:=1) (C:=C) zero_le_one zero_le_one
    ((quad_nn _).trans hu) (by simpa using hu : quad (u-z) ≤ 1^2*C)
    (by simpa [eq] using hv : quad (z-v) ≤ 1^2*C)
  linarith only [h]

variable [AddCommGroup G] {D : Finset G} {g h t : G} {φ : G → ℝ}

def Cluster (D : Finset G) (φ : G → ℝ) (C : ℝ) :=
  ∃ z, ∀ g ∈ D, quad (translate g φ - z) ≤ C

theorem Cluster.pair (a : Cluster D φ C) (hg : g ∈ D) (hh : h ∈ D) :
    quad (translate (g-h) φ - φ) ≤ 4*C := by
  obtain ⟨z,le⟩ := a
  have eq : translate h (translate (g-h) φ - φ) = translate g φ - translate h φ := by
    funext i
    simp only [translate,Pi.sub_apply,show i+h+(g-h) = i+g by abel]
  rw [← quad_translate h,eq]
  exact diff (le _ hg) (le _ hh)

theorem Cluster.ball (a : Cluster D φ C) (cp : 0 ≤ C) (ht : Flow.Ball D k t) :
    quad (translate t φ - φ) ≤ (k:ℝ)^2*(4*C) := by
  induction ht with
  | zero =>
    rw [show translate 0 φ = φ by funext i; simp [translate],sub_self]
    simp [quad]
  | @step k t g h _ hg hh ih =>
    let w := translate t (translate (g-h) φ - φ)
    have hw : quad w ≤ (1:ℝ)^2*(4*C) := by
      rw [one_pow,one_mul,show quad w = _ from quad_translate t _]
      exact a.pair hg hh
    have eq : translate (t+(g-h)) φ - φ = translate t φ - φ + w := by
      funext i
      simp only [translate,Pi.sub_apply,Pi.add_apply,w,add_assoc]
      ring
    rw [eq,Nat.cast_succ]
    exact triangle (by positivity) (by positivity) (by positivity) ih hw

end ModularGame.Smooth
