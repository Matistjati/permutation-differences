import ModularGame.Appending
import ModularGame.Stochastic

/-!
# Uniform finite products and one-coordinate resampling
-/
open Finset
noncomputable section
namespace ModularGame.Samples

variable {α β J : Type*} [Fintype α] [Fintype β]

def avg (f : α → ℝ) : ℝ := (∑ x, f x)/(Fintype.card α:ℝ)

theorem mono {f g : α → ℝ} (le : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => le i)) (by positivity)

theorem constant [Nonempty α] (c : ℝ) : avg (α:=α) (fun _ => c) = c := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_pos.ne'

theorem add (f g : α → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg,sum_add_distrib,add_div]
  rfl

theorem scale (c : ℝ) (f : α → ℝ) : avg (fun i => c*f i) = c*avg f := by
  rw [avg,← mul_sum,mul_div_assoc]
  rfl

theorem right (f : α → ℝ) (c : ℝ) : avg (fun i => f i*c) = avg f*c := by
  simp only [mul_comm _ c,scale]

theorem total (f : α → β → ℝ) : avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg]
  rw [sum_comm,sum_div]

theorem commute (f : α → β → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem product (f : α × β → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg,← sum_div,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  rw [div_div, mul_comm]

theorem move (σ : α ≃ β) (f : β → ℝ) : avg (fun i => f (σ i)) = avg f := by
  rw [avg,avg,Equiv.sum_comp,Fintype.card_congr σ]

variable [Fintype J] [DecidableEq J] [Nonempty α]

theorem resample (i : J) (f : (J → α) → ℝ) :
    avg f = avg (fun x => avg (fun z => f (Function.update x i z))) := by
  let e := Equiv.ofBijective (Append.resample (α:=α) i) (Append.resample_twice i).bijective
  have eq := move e (fun x => f x.1)
  rw [product,product] at eq
  simp only [constant] at eq
  exact eq.symm

theorem single (i : J) (f : α → ℝ) : avg (fun x : J → α => f (x i)) = avg f := by
  rw [resample i]
  simp only [Function.update_self,constant]

theorem distinct {i j : J} (ne : i ≠ j) (f g : α → ℝ) :
    avg (fun x : J → α => f (x i) * g (x j)) = avg f * avg g := by
  rw [resample i]
  simp only [Function.update_self,Function.update_of_ne ne.symm,right,scale,single]

end ModularGame.Samples
