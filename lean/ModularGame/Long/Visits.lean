import ModularGame.Long.Sample
import ModularGame.WalkPrefix

/-!
# Visits in the first part of the walks

Count each destination at most once per packet. These counts
suffice for discarding packets and charging overlapping pairs,
even if paths still contain loops.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {α G : Type*} [Fintype α] [Nonempty α] [AddCommGroup G]
  {σ : Equiv.Perm G} {x : α → G} {j : ℕ}

def visit (σ : Equiv.Perm G) (x : α → G) (u : G) (e : Packet α j) (i : Fin (j+1)) :=
  position σ x u e i + x (e i)

def touch (σ : Equiv.Perm G) (x : α → G) (j : ℕ) (u : G) (e : Packet α j) (w : G) :=
  flag (∃ i, visit σ x u e i = w)

omit [Fintype α] [Nonempty α] in
theorem position_update (σ : Equiv.Perm G) (x : α → G) (u : G) (e : Packet α j)
    (i : Fin (j+1)) (v : α) :
    position σ x u (Function.update e i v) i = position σ x u e i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have eq : initial (Function.update e i.succ v) i = initial e i := by
      funext a
      unfold initial
      apply Function.update_of_ne
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE,Fin.val_succ] at this
      omega
    simp only [position,Fin.cases_succ,eq]

theorem visit_rate (inj : Function.Injective x) (σ : Equiv.Perm G)
    (u w : G) (i : Fin (j+1)) :
    avg (fun e : Packet α j => flag (visit σ x u e i = w)) ≤ 1/(Fintype.card α:ℝ) := by
  rw [resample i]
  apply le_trans _ (constant (α:=Packet α j) _).le
  apply mono
  intro e
  simp only [visit,position_update,Function.update_self]
  by_cases hit : ∃ v, position σ x u e i + x v = w
  · obtain ⟨v,hv⟩ := hit
    rw [← hv]
    simp only [add_right_inj,inj.eq_iff]
    exact (one v).le
  push Not at hit
  simp only [flag_not (hit _),constant]
  positivity

theorem touch_rate (inj : Function.Injective x) (σ : Equiv.Perm G)
    (u w : G) (j : ℕ) :
    avg (fun e => touch σ x j u e w) ≤ (j+1:ℝ)/(Fintype.card α) := by
  apply (mono (fun e : Packet α j => Samples.union (fun i => visit σ x u e i = w))).trans
  rw [Samples.total]
  apply (sum_le_sum (s:=univ) (fun i _ => visit_rate inj σ u w i)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

variable [Fintype G]

omit [Fintype α] [Nonempty α] in
theorem touch_mass (σ : Equiv.Perm G) (x : α → G) (u : G) (e : Packet α j) :
    ∑ w, touch σ x j u e w ≤ j+1 := by
  classical
  apply (sum_le_sum (s:=univ) (fun w _ => Samples.union (fun i => visit σ x u e i = w))).trans
  rw [sum_comm]
  simp [flag]

omit [Fintype α] [Nonempty α] in
theorem touch_column (σ : Equiv.Perm G) (x : α → G) (w : G) (e : Packet α j) :
    ∑ u, touch σ x j u e w ≤ j+1 := by
  classical
  apply (sum_le_sum (s:=univ) (fun u _ => Samples.union (fun i => visit σ x u e i = w))).trans
  rw [sum_comm]
  have line (i : Fin (j+1)) : ∑ u, flag (visit σ x u e i = w) = 1 := by
    have inj : Function.Injective (fun u => visit σ x u e i) :=
      (add_left_injective (x (e i))).comp (position_injective σ x e i)
    let eq := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
    exact (eq.sum_comp (fun y => flag (y=w))).trans (by simp [flag])
  simp only [line,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_succ,mul_one,le_refl]

theorem touch_col (σ : Equiv.Perm G) (x : α → G) (j : ℕ) (w : G) :
    ∑ u, matrix (touch σ x j) u w ≤ j+1 := by
  change ∑ u, avg (fun e => touch σ x j u e w) ≤ _
  rw [← Samples.total (fun e u => touch σ x j u e w)]
  exact (mono (fun e => touch_column σ x w e)).trans_eq (constant _)

theorem touch_row (inj : Function.Injective x) (σ : Equiv.Perm G) (u : G) (j : ℕ) :
    quad ((matrix (touch σ x j)).row u) ≤ (j+1:ℝ)^2 / Fintype.card α := by
  have sum : ∑ w, matrix (touch σ x j) u w ≤ j+1 := by
    change ∑ w, avg (fun e => touch σ x j u e w) ≤ _
    rw [← Samples.total (fun e w => touch σ x j u e w)]
    exact (mono (fun e => touch_mass σ x u e)).trans_eq (constant _)
  rw [quad_sum]
  apply le_trans (b:=∑ w, matrix (touch σ x j) u w * ((j+1:ℝ)/Fintype.card α))
  · apply sum_le_sum
    intro w _
    have nn : 0 ≤ matrix (touch σ x j) u w :=
      div_nonneg (sum_nonneg (fun _ _ => flag_nn _)) (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (touch_rate inj σ u w j) nn
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right sum (by positivity)).trans_eq (by ring)

variable [DecidableEq G] {U : Finset G} {B : ℝ}

def visitBound (m n a Q j : ℕ) (B : ℝ) :=
  Q^2 * ((m:ℝ)^2/n * (j+1:ℝ)^2 + B*((j+1:ℝ)^2/a)) + m*Q*(j+1:ℝ)

theorem first_visits (inj : Function.Injective x) (σ : Equiv.Perm G)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ B) (bp : 0 ≤ B) (Q j : ℕ) :
    avg (fun h => avg (fun z => energy (weights (sample U Q (touch σ x j) h) z))) ≤
      visitBound U.card (Fintype.card G) (Fintype.card α) Q j B := by
  refine reflected _ (fun _ _ _ => flag_nn _) ?_ (touch_mass _ _) (touch_col _ _ _)
    (fun u => touch_row inj σ u j) flat bp Q
  intro i e w
  unfold flag
  split <;> norm_num

end ModularGame.Long
