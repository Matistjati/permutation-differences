import ModularGame.Support.Moment

/-!
# Identifying the actual successors of positive mass

Extract the finite distribution from the continuation operator,
including an explicit description of its support.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Support

variable {A J : Type*} {valid : A → Prop} {p : ℝ} {K : (A → ℝ) → ℝ}

def mass (K : (A → ℝ) → ℝ) (a : A) := K (fun b => if b = a then 1 else 0)

theorem Moment.sum_in (h : Moment valid p K) (S : Finset J) (u : J → A → ℝ) :
    K (fun a => ∑ j ∈ S, u j a) = ∑ j ∈ S, K (u j) := by
  induction S using Finset.induction_on with
  | empty => simp [h.constant]
  | @insert j S hj ih =>
    simp only [sum_insert hj,h.plus,ih]

theorem Moment.nonneg (h : Moment valid p K) (a : A) : 0 ≤ mass K a := by
  have b : K (fun _ => 0) ≤ mass K a := h.mono (by intro b _; split <;> norm_num)
  simpa only [h.constant,mul_zero] using b

theorem Moment.supported (h : Moment valid p K) {a : A} (pos : 0 < mass K a) : valid a := by
  by_contra bad
  have b : mass K a ≤ K (fun _ => 0) := by
    apply h.mono
    intro b hb
    have ne : b ≠ a := by rintro rfl; contradiction
    simp [ne]
  rw [h.constant,mul_zero] at b
  exact pos.not_ge b

theorem Moment.expand [Fintype A] (h : Moment valid p K) (u : A → ℝ) :
    K u = ∑ a, u a * mass K a := by
  let f (a b : A) := u a * (if b = a then 1 else 0)
  have eq : u = fun b => ∑ a, f a b := by funext b; simp [f]
  calc
    K u = K (fun b => ∑ a, f a b) := congrArg K eq
    _ = ∑ a, K (f a) := h.sum_in univ f
    _ = ∑ a, u a * mass K a := sum_congr rfl fun _ _ => h.scale _ _

theorem Moment.total [Fintype A] (h : Moment valid p K) : ∑ a, mass K a = p := by
  simpa only [h.constant,mul_one,one_mul] using (h.expand (fun _ => 1)).symm

theorem Moment.exists_positive [Finite A] (h : Moment valid p K) (pos : 0 < p) :
    ∃ a, 0 < mass K a ∧ valid a := by
  let _ := Fintype.ofFinite A
  by_contra bad
  have le : ∑ a, mass K a ≤ 0 := by
    apply sum_nonpos
    exact fun a _ => le_of_not_gt fun lt => bad ⟨a,lt,h.supported lt⟩
  rw [h.total] at le
  exact pos.not_ge le

theorem finite_matching (I G : Type*) [Finite I] [Finite G] : Finite (Matching I G) := by
  apply Finite.of_injective (fun M => (M.used,M.src))
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

end ModularGame.Support
