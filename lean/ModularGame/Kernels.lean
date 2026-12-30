import ModularGame.Moves

/-!
# Probability kernels for the cut argument

This file uses unnormalized convolution of real-valued functions.
Kernels have mass one. The integer parameter s bounds the largest
coordinate by 1/s. The supply is a sum of translates over the holes.
-/
open Finset
noncomputable section
namespace ModularGame.Flow
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {D T H : Finset G} {ρ ν : G → ℝ} {a : G} {s t k : ℕ} {R L : ℝ}

structure Kernel (s : ℕ) (ρ : G → ℝ) : Prop where
  pos : 0 < s
  nn : ∀ v, 0 ≤ ρ v
  mass : ∑ v, ρ v = 1
  bound : ∀ v, s * ρ v ≤ 1

def uniform (T : Finset G) (v : G) : ℝ := if v ∈ T then 1 / T.card else 0

omit [AddCommGroup G] in
theorem uniform_kernel (pos : 0 < T.card) : Kernel T.card (uniform T) := by
  have p : (T.card : ℝ) ≠ 0 := by positivity
  refine ⟨pos,fun v => ?_,?_,fun v => ?_⟩
  · unfold uniform
    split <;> positivity
  · unfold uniform
    rw [← sum_filter,show univ.filter (fun v => v ∈ T) = T by ext; simp,
      sum_const,nsmul_eq_mul]
    field_simp
  · unfold uniform
    split
    · exact le_of_eq (by field_simp)
    · simp

theorem supported (pos : 0 < s) (enough : s ≤ (ball T k).card) :
    ∃ ν : G → ℝ, Kernel s ν ∧ ∀ v, ν v ≠ 0 → Ball T k v := by
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq enough
  refine ⟨uniform S,?_,?_⟩
  · rw [← eq]
    exact uniform_kernel (by rwa [eq])
  · intro v nz
    by_cases mem : v ∈ S
    · exact mem_ball.mp (sub mem)
    · exact (nz (by simp [uniform,mem])).elim

omit [DecidableEq G] in
theorem Kernel.conv (q : Kernel s ρ) (r : Kernel t ν) : Kernel t (smooth ρ ν) := by
  refine ⟨r.pos,?_,?_,?_⟩
  · intro x
    exact sum_nonneg fun v _ => mul_nonneg (r.nn v) (q.nn _)
  · unfold smooth
    rw [sum_comm]
    have row (v : G) : ∑ x, ν v * ρ (x-v) = ν v := by
      have e : ∑ x, ρ (x-v) = ∑ x, ρ x := (Equiv.subRight v).sum_comp ρ
      rw [← mul_sum,e,q.mass,mul_one]
    simp only [row,r.mass]
  · intro x
    unfold smooth
    rw [mul_sum]
    have e : ∑ v, ρ (x-v) = ∑ v, ρ v := (Equiv.subLeft x).sum_comp ρ
    apply le_trans _ (le_of_eq (e.trans q.mass))
    apply sum_le_sum
    intro v _
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (q.nn _) (r.bound _)

def supply (H : Finset G) (R : ℝ) (ρ : G → ℝ) (x : G) :=
  ∑ t ∈ H, R * ρ (x-t)

omit [DecidableEq G] in
theorem Kernel.supply_nn (q : Kernel s ρ) (H : Finset G) (rp : 0 ≤ R) (x : G) :
    0 ≤ supply H R ρ x := sum_nonneg fun _ _ => mul_nonneg rp (q.nn _)

omit [DecidableEq G] in
theorem Kernel.supply_mass (q : Kernel s ρ) (H : Finset G) (R : ℝ) :
    ∑ x, supply H R ρ x = H.card * R := by
  unfold supply
  rw [sum_comm]
  have line (t : G) : ∑ x, R * ρ (x-t) = R := by
    have e : ∑ x, ρ (x-t) = ∑ x, ρ x := (Equiv.subRight t).sum_comp ρ
    rw [← mul_sum,e,q.mass,mul_one]
  rw [sum_congr rfl (fun t _ => line t),sum_const,nsmul_eq_mul]

omit [DecidableEq G] in
theorem smooth_supply (H : Finset G) (R : ℝ) (ρ ν : G → ℝ) :
    smooth (supply H R ρ) ν = supply H R (smooth ρ ν) := by
  funext x
  simp only [smooth,supply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro v _
  rw [show x-v-t=x-t-v by abel]
  ring

def test (s : ℕ) (ρ : G → ℝ) (x t : G) := s * ρ (x-t)

def Low (H : Finset G) (L : ℝ) (s : ℕ) (ρ : G → ℝ) :=
  ∀ x, ∑ t ∈ H, test s ρ x t ≤ L

omit [DecidableEq G] [Fintype G] in
theorem low_peak (good : Low H L s ρ) (pos : 0 < s) (rp : 0 ≤ R) (x : G) :
    supply H R ρ x ≤ R*L/s := by
  rw [le_div_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_left (good x) rp
  simp only [test,← mul_sum] at e
  rw [supply,← mul_sum]
  linarith

omit [DecidableEq G] in
theorem Kernel.test_mean (q : Kernel s ρ) (x : G) :
    Mixing.mean (test s ρ x) = (s:ℝ) / Fintype.card G := by
  have e : ∑ t, ρ (x-t) = ∑ t, ρ t := (Equiv.subLeft x).sum_comp ρ
  unfold Mixing.mean test
  rw [← mul_sum,e,q.mass,mul_one]

omit [Fintype G] in
theorem uniform_supply (H : Finset G) (dp : 0 < D.card) (R : ℝ) (q : G) :
    supply H (R*D.card) (uniform D) q = R * (H.filter (fun t => q-t ∈ D)).card := by
  have p : (D.card:ℝ) ≠ 0 := by positivity
  have e (t : G) : R * D.card * uniform D (q-t) = if q-t ∈ D then R else 0 := by
    unfold uniform
    split
    · field_simp
    · exact mul_zero _
  simp only [supply,e,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

end ModularGame.Flow
