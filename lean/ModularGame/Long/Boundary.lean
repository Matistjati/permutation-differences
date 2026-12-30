import ModularGame.Flow

/-!
# Boundary smoothing with a quadratic bound

Allow an additive loss at each scale. A quadratic bound for the
current supply then suffices for all cut sets and all permutations
simultaneously. The radii and distributions may vary with the scale.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Flow

variable {G : Type*} [DecidableEq G] [Fintype G]
  {f g ρ : G → ℝ} {D : Finset G} {j k : ℕ} {N H t : ℝ}

def energy (f : G → ℝ) := ∑ q, (f q)^2

omit [DecidableEq G] in
theorem energy_nn (f : G → ℝ) : 0 ≤ energy f := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq G] in
theorem cauchy (f : G → ℝ) (A : Finset G) :
    (∑ q ∈ A, f q)^2 ≤ A.card * energy f := by
  have sq := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at sq
  exact sq.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _))

omit [DecidableEq G] in
theorem absorbed (A : Finset G) (np : 0 < N) (tp : 0 < t)
    (bound : A.card * energy f ≤ N * H) :
    ∑ q ∈ A, f q ≤ N/(8*t) + 2*t*H := by
  let s := ∑ q ∈ A, f q
  have sq : s^2 ≤ N * H := (cauchy f A).trans bound
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ np
  change N*((s-2*t*H)*(8*t)) ≤ N*N
  linarith only [sq_nonneg (4*t*s-N),mul_le_mul_of_nonneg_left sq
    (show 0 ≤ 16*t^2 by positivity)]

variable [AddCommGroup G] {v : G}

theorem shifted (hv : Ball D k v) (A : Finset G) (σ : Equiv.Perm G)
    (nn : ∀ q, 0 ≤ f q) (np : 0 < N) (tp : 0 < t)
    (bound : 2*k*energy f ≤ N*H) :
    ∑ q ∈ A, f q ≤ (∑ q ∈ A, f (q-v)) + (N/(8*t) + 2*t*H*(boundary A D σ).card) := by
  let B := shift A (-v)
  let E := A \ B
  have sub : A ⊆ B ∪ E := by
    intro q hq
    by_cases h : q ∈ B
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hq,h⟩)
  have dis : Disjoint B E := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have e := sum_le_sum_of_subset_of_nonneg sub (f:=f) fun i _ _ => nn i
  have eq : ∑ q ∈ B, f q = ∑ q ∈ A, f (q-v) := by
    rw [show B = shift A (-v) by rfl,shift,sum_image (add_left_injective (-v)).injOn]
    simp only [sub_eq_add_neg]
  rw [sum_union dis,eq] at e
  have diff := hv.neg.diff A σ
  rw [card_sdiff_comm (shift_card A (-v))] at diff
  have d : (E.card:ℝ) ≤ 2*k*(boundary A D σ).card := by exact_mod_cast diff
  apply e.trans
  apply add_le_add le_rfl
  rw [mul_assoc (2*t)]
  apply absorbed E np tp
  linarith only [mul_le_mul_of_nonneg_right d (energy_nn f),
    mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) (boundary A D σ).card)]

theorem smooth_step (A : Finset G) (σ : Equiv.Perm G)
    (nn : ∀ q, 0 ≤ f q) (np : 0 < N) (tp : 0 < t)
    (bound : 2*k*energy f ≤ N*H)
    (weights : ∀ v, 0 ≤ ρ v) (total : ∑ v, ρ v = 1)
    (supp : ∀ v, ρ v ≠ 0 → Ball D k v) :
    ∑ q ∈ A, f q ≤ (∑ q ∈ A, smooth f ρ q) +
      (N/(8*t) + 2*t*H*(boundary A D σ).card) := by
  let c := N/(8*t) + 2*t*H*(boundary A D σ).card
  have term (v : G) (_ : v ∈ univ) :
      ρ v * (∑ q ∈ A, f q) ≤ ρ v * ((∑ q ∈ A, f (q-v)) + c) := by
    by_cases hv : ρ v = 0
    · simp [hv]
    exact mul_le_mul_of_nonneg_left (shifted (supp v hv) A σ nn np tp bound) (weights v)
  have all := sum_le_sum term
  rw [← sum_mul,total,one_mul] at all
  simp only [mul_add,sum_add_distrib,← sum_mul,total,one_mul,mul_sum] at all
  unfold smooth
  rw [sum_comm (s:=A)]
  exact all

inductive Chain (D : Finset G) (N H : ℝ) : (G → ℝ) → (G → ℝ) → ℕ → Prop
  | start (f : G → ℝ) : Chain D N H f f 0
  | step {f g ρ : G → ℝ} {j k : ℕ} (prev : Chain D N H f g j)
      (nn : ∀ q, 0 ≤ g q) (bound : 2*k*energy g ≤ N*H)
      (weights : ∀ v, 0 ≤ ρ v) (total : ∑ v, ρ v = 1)
      (supp : ∀ v, ρ v ≠ 0 → Ball D k v) :
      Chain D N H f (smooth g ρ) (j+1)

theorem Chain.telescope (run : Chain D N H f g j) (np : 0 < N) (tp : 0 < t)
    (A : Finset G) (σ : Equiv.Perm G) :
    ∑ q ∈ A, f q ≤ (∑ q ∈ A, g q) +
      j*(N/(8*t) + 2*t*H*(boundary A D σ).card) := by
  induction run with
  | start => simp
  | step _ nn bound weights total supp ih =>
    have step := smooth_step A σ nn np tp bound weights total supp
    push_cast
    linarith

theorem Chain.cut {P : ℝ} (run : Chain D N H f g j) (np : 0 < N)
    (last : energy g ≤ N*P) (A : Finset G) (σ : Equiv.Perm G) :
    ∑ q ∈ A, f q ≤ N/8 + 2*(j+1:ℝ)*P*A.card +
      2*j*(j+1:ℝ)*H*(boundary A D σ).card := by
  let t : ℝ := j+1
  have tp : 0 < t := by unfold t; positivity
  have low := run.telescope np tp A σ
  have pay := absorbed A np tp (f:=g) (H:=P*A.card)
    (by linarith only [mul_le_mul_of_nonneg_left last (Nat.cast_nonneg (α:=ℝ) A.card)])
  have cancel : t * (N/(8*t)) = N/8 := by field_simp
  unfold t at low pay cancel
  linarith only [low,pay,cancel]

end ModularGame.Long
