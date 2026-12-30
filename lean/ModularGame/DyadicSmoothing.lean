import ModularGame.SmoothingStep

/-!
# Dyadic smoothing of a starting distribution

At scale s use the growth of the difference ball to smooth over 2s
points. The squared translation charge is proportional to s. The
sum of all such charges is controlled by the final scale.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G : Type*} [Fintype G] {u v : G → ℝ} {e R C : ℝ} {s d k j M w : ℕ}

def rate (d : ℕ) (R C e : ℝ) := 1296*R*C / (e*(d:ℝ)^2)

theorem rate_bound (ep : 0 < e) (cp : 0 ≤ C) (dp : 0 < d)
    (low : s * quad u ≤ R) (rad : k*d ≤ 18*s) :
    quad u * (k^2*(4*C)) / e ≤ s * rate d R C e := by
  have sq : ((k:ℝ) * d)^2 ≤ (18 * (s:ℝ))^2 := by
    exact_mod_cast Nat.pow_le_pow_left rad 2
  have h := (mul_le_mul_of_nonneg_left sq (quad_nn u))
  have g : quad u * ((k:ℝ)*d)^2 ≤ 324*s*R := by
    linarith only [h,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) s)]
  rw [rate]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right g cp]

def size (d j : ℕ) := 2^j*d

theorem size_succ (d j : ℕ) : size d (j+1) = 2*size d j := by
  rw [size,size,pow_succ',mul_assoc]

theorem size_min (d j : ℕ) : d ≤ size d j := Nat.le_mul_of_pos_left _ (by positivity)

theorem choose_size (dp : 0 < d) (lo : d ≤ M) (hi : M ≤ 2^w) :
    ∃ j ≤ w, size d j ≤ M ∧ M ≤ 2*size d j := by
  have h := hi.trans (Nat.le_mul_of_pos_right _ dp)
  clear hi
  change M ≤ size d w at h
  induction w with
  | zero => exact ⟨0,le_rfl,by simpa [size] using lo,by omega⟩
  | succ w ih =>
    rw [size_succ] at h
    rcases le_total M (size d w) with ha | ha
    · obtain ⟨j,l,a,b⟩ := ih ha
      exact ⟨j,by omega,a,b⟩
    exact ⟨w,by omega,ha,h⟩

variable [AddCommGroup G] [DecidableEq G] {D : Finset G} {φ : G → ℝ}

theorem cascade (a : Cluster D φ C) (cp : 0 ≤ C) (ep : 0 < e) (rp : 1 ≤ R)
    (dp : 0 < d) (ne : D.Nonempty) (seed : d ≤ 2*(Flow.ball D 1).card)
    (sub : Subprob u) (low : d * quad u ≤ R) (reach : size d j ≤ (Flow.reach D).card) :
    ∃ v, Subprob v ∧ size d j * quad v ≤ R ∧
      2*(u ⬝ᵥ φ) ≤ 2*(v ⬝ᵥ φ) + j*e + size d j * rate d R C e := by
  induction j with
  | zero =>
    refine ⟨u,sub,by simpa [size] using low,?_⟩
    rw [Nat.cast_zero,zero_mul,add_zero]
    apply le_add_of_nonneg_right
    have := zero_le_one.trans rp
    unfold rate
    positivity
  | succ j ih =>
    rw [size_succ] at reach ⊢
    obtain ⟨v,hv,prev,bound⟩ := ih (by omega)
    have le := size_min d j
    obtain ⟨k,width,length⟩ := Flow.radius_bound dp (by omega) reach ne seed
    obtain ⟨ρ,q,supp⟩ := Flow.supported (by omega) width
    have step := a.smooth cp ep q supp v
    have rad : k*d ≤ 18*size d j := by omega
    have cost := rate_bound ep cp dp prev rad
    refine ⟨_,hv.advance (jump_bi q),(hv.smoothed q).trans rp,?_⟩
    push_cast
    linarith only [bound,step,cost]

theorem test (a : Cluster D φ C) (cp : 0 ≤ C) (ep : 0 < e) (rp : 1 ≤ R)
    (dp : 0 < d) (ne : D.Nonempty) (seed : d ≤ 2*(Flow.ball D 1).card)
    (sub : Subprob u) (low : d * quad u ≤ R) (lo : d ≤ M) (hi : M ≤ 2^w)
    (reach : M ≤ (Flow.reach D).card) :
    2*(u ⬝ᵥ φ) ≤ quad φ + 2*R/M + w*e + M*rate d R C e := by
  obtain ⟨j,jw,lt,gt⟩ := choose_size dp lo hi
  obtain ⟨v,_,small,cost⟩ := cascade a cp ep rp dp ne seed sub low (lt.trans reach)
  have mp := dp.trans_le lo
  have endcost : quad v ≤ 2*R/M := by
    rw [le_div_iff₀ (by positivity)]
    have gc : (M:ℝ) ≤ 2*(size d j:ℝ) := by exact_mod_cast gt
    linarith only [small,mul_le_mul_of_nonneg_right gc (quad_nn v)]
  have nonneg : 0 ≤ rate d R C e := by
    have := zero_le_one.trans rp
    unfold rate
    positivity
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lt) nonneg
  have pay := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr jw) ep.le
  linarith only [cost,twice v φ,endcost,le,pay]

end ModularGame.Smooth
