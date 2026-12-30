import ModularGame.DyadicSmoothing

/-!
# Smoothing from a robust generating distribution

The support hypothesis is imposed only on sets retaining all but
1/(16w) of the measure. The set used in the proof is allowed to
depend on the test function.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {μ u φ : G → ℝ} {J R E : ℝ} {s d M w : ℕ}

def Robust (μ : G → ℝ) (d M w : ℕ) :=
  ∀ D : Finset G, 16*(w:ℝ)*(∑ g ∈ Dᶜ, μ g) ≤ 1 →
    D.Nonempty ∧ d ≤ 2*(Flow.ball D 1).card ∧ M ≤ (Flow.reach D).card

theorem cluster_exists (q : Flow.Kernel s μ) (φ : G → ℝ) (w : ℕ) :
    ∃ D : Finset G, Cluster D φ (16*w*defect (jump μ) φ) ∧
      16*(w:ℝ)*(∑ g ∈ Dᶜ, μ g) ≤ 1 := by
  let V g := quad (translate g φ - jump μ *ᵥ φ)
  let E := defect (jump μ) φ
  let D := univ.filter (fun g => V g ≤ 16*w*E)
  have nn (g : G) : 0 ≤ μ g * V g := mul_nonneg (q.nn g) (quad_nn _)
  have defE : ∑ g, μ g * V g = E := (defect_expand q φ).symm
  have large (g : G) (hg : g ∈ Dᶜ) : 16*w*E < V g := by
    exact lt_of_not_ge (fun h => mem_compl.mp hg (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨D,⟨jump μ *ᵥ φ,fun g hg => (mem_filter.mp hg).2⟩,?_⟩
  rcases ((jump_bi q).defect_nn φ).eq_or_lt with zero | pos
  · have ez : E = 0 := zero.symm
    have le (g : G) (hg : g ∈ Dᶜ) : μ g = 0 := by
      have vp := large g hg
      rw [ez,mul_zero] at vp
      have bound := single_le_sum (f:=fun g => μ g*V g) (fun g _ => nn g) (mem_univ g)
      rw [defE,ez] at bound
      exact le_antisymm (nonpos_of_mul_nonpos_left bound vp) (q.nn g)
    rw [sum_eq_zero le,mul_zero]
    exact zero_le_one
  · have h := sum_le_sum (fun g hg => mul_le_mul_of_nonneg_left (large g hg).le (q.nn g))
    have top := sum_le_univ_sum_of_nonneg (s:=Dᶜ) (f:=fun g => μ g*V g) nn
    rw [← sum_mul] at h
    rw [defE] at top
    apply le_of_mul_le_mul_right _ (show 0 < E from pos)
    linarith only [h,top]

def fee (R : ℝ) (w M : ℕ) := 41472*R / (w*(M:ℝ))

theorem fee_pos (rp : 1 ≤ R) (wp : 0 < w) (mp : 0 < M) : 0 < fee R w M := by
  have := zero_lt_one.trans_le rp
  unfold fee
  positivity

theorem fee_cost (wp : 0 < w) (mp : 0 < M) (R : ℝ) :
    2*R/M + w*fee R w M = 41474*R/(M:ℝ) := by
  unfold fee
  field_simp
  ring

theorem budget (rp : 1 ≤ R) (_wp : 0 < w) (dp : 0 < d) (_mp : 0 < M)
    (nn : 0 ≤ E) (large : (w:ℝ)^2*M^2 ≤ J*d^2) :
    M * rate d R (16*w*E) (fee R w M) ≤ (J/2) * E := by
  have := zero_lt_one.trans_le rp
  unfold rate fee
  field_simp
  linarith only [mul_le_mul_of_nonneg_right large nn]

theorem generator (q : Flow.Kernel s μ) (rob : Robust μ d M w)
    (sub : Subprob u) (low : d * quad u ≤ R) (rp : 1 ≤ R)
    (wp : 0 < w) (dp : 0 < d) (lo : d ≤ M) (hi : M ≤ 2^w)
    (jp : 0 ≤ J) (large : (w:ℝ)^2*M^2 ≤ J*d^2) :
    form (control (jump μ) J) u ≤ 41474*R/(M:ℝ) := by
  let P := jump μ
  let φ := control P J *ᵥ u
  let E := defect P φ
  have r : Bi P := jump_bi q
  have nn : 0 ≤ E := r.defect_nn _
  have mp := dp.trans_le lo
  obtain ⟨D,a,h⟩ := cluster_exists q φ w
  obtain ⟨ne,seed,reach⟩ := rob D h
  have pay := test a (by change 0 ≤ 16*w*E; positivity) (fee_pos rp wp mp)
    rp dp ne seed sub low lo hi reach
  have lim := budget rp wp dp mp nn large
  have charge : quad φ + (J/2)*E = u ⬝ᵥ φ :=
    (penalty_eq P J φ).symm.trans (r.energy_eq jp u)
  change 2*(u ⬝ᵥ φ) ≤ quad φ+2*R/M+w*fee R w M+M*rate d R (16*w*E) (fee R w M) at pay
  change u ⬝ᵥ φ ≤ _
  linarith only [pay,charge,lim,fee_cost wp mp R]

end ModularGame.Smooth
