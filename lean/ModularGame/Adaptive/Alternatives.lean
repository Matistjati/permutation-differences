import ModularGame.Adaptive.Threshold
import ModularGame.Hierarchy.Main

/-!
# The frequent and dense algorithms in a common interface
-/
open Finset Filter
noncomputable section
namespace ModularGame.Adaptive

abbrev Algorithm (I G : Type*) :=
  (I ≃ G) → (I ≃ G) → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop

variable {I G : Type*} [Fintype I] [DecidableEq G] [Fintype G] [AddCommGroup G]
  {x : I → G} {w T : ℕ} {P : Algorithm I G} {K : ℝ}

def Result (x : I → G) (P : Algorithm I G) (b : ℝ) :=
  ∃ (a d : I ≃ G) (c : ℝ) (cost done : ℕ → ℝ),
    P a d c cost done ∧ (∀ i, x i = a i + d i) ∧ Tendsto cost atTop (nhds c) ∧
      Tendsto done atTop (nhds 1) ∧ c ≤ b

omit [Fintype I] [DecidableEq G] [Fintype G] in
theorem Result.mono {a b : ℝ} (h : Result x P a) (le : a ≤ b) : Result x P b := by
  obtain ⟨_,_,_,_,_,r,w,t,u,low⟩ := h
  exact ⟨_,_,_,_,_,r,w,t,u,low.trans le⟩

variable [DecidableEq I]

inductive Frequent (x : I → G) (w : ℕ) :
    (I ≃ G) → (I ≃ G) → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | run {H : Hierarchy.Profile G (J x)} {d : G} {a b : I ≃ G} {z : ℕ}
      {c : ℝ} {cost done : ℕ → ℝ}
      (counts : H.f = freq univ x) (high : Top H.f (univ.image x) H.Y (J x))
      (inside : d ∈ H.Y)
      (proc : Hierarchy.Process H x w (Fintype.card G) (Hierarchy.start d) c cost done)
      (route : Hierarchy.Route H x w (Fintype.card G) (Hierarchy.start d) a b z) :
      Frequent x w a b ((↑(Fintype.card G*w:ℕ):ℝ)+c)
        (fun t => (↑(Fintype.card G*w:ℕ):ℝ)+cost t) done

def Dense (x : I → G) (w : ℕ) : Algorithm I G := fun a b c cost done =>
  Support.Process x w (Matching.empty I G) c cost done ∧
    Support.Route x w (Matching.empty I G) a b

def overhead (w : ℕ) : ℝ := 2^74*((w:ℝ)+2)^6

theorem frequent (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (big : Fintype.card G < 2^w) :
    Result x (Frequent x w) (Fintype.card G*(J x:ℝ)*overhead w) := by
  have pos : 0 < Fintype.card I := by rw [size]; exact Fintype.card_pos
  obtain ⟨Y,t,mass⟩ := chosen x pos
  rw [size] at mass
  obtain ⟨H,d,c,cost,done,counts,same,inside,proc,left,right,fee,a,b,z,route,value,_⟩ :=
    Hierarchy.frequent_abelian size zero t.size.le mass big
  subst Y
  have high : Top H.f (univ.image x) H.Y (J x) := counts.symm ▸ t
  refine ⟨a,b,_,_,done,.run counts high inside proc route,value,left,right,fee.trans ?_⟩
  unfold Hierarchy.budget overhead
  push_cast
  linarith only [show (0:ℝ) ≤ Fintype.card G*(J x:ℝ)*((w:ℝ)+2)^6 by positivity]

theorem dense (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) :
    Result x (Dense x w)
      (Fintype.card G*((Fintype.card G:ℝ)/Support.support x)*overhead w) := by
  obtain ⟨c,cost,done,run,left,right,fee,a,b,route,value⟩ := Support.dense_abelian size zero big lo
  refine ⟨a,b,c,cost,done,⟨run,route⟩,value,left,right,?_⟩
  have pos := Support.support_pos size x
  apply le_of_mul_le_mul_right _ pos
  apply fee.trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ pos.ne']
  unfold Support.budget overhead
  push_cast
  have low : (w:ℝ)^5 ≤ ((w:ℝ)+2)^6 := by
    exact (pow_le_pow_left₀ (by positivity) (show (w:ℝ) ≤ w+2 by norm_num) _).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) w]) (by decide))
  linarith only [mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ (Fintype.card G:ℝ)^2 by positivity)]

end ModularGame.Adaptive
