import ModularGame.Long.WindowBudget
import ModularGame.Long.Flat
import ModularGame.Long.ListTrial

/-!
# The setup and tail inequalities from the coarse hypotheses
-/
open Finset
noncomputable section
namespace ModularGame.Long.Window
open Samples Scale

variable {n m a z d w L Λ : ℕ}

theorem one_load (s : Setting n m z w 1 L) :
    (z:ℝ)*Real.exp (2*((m:ℝ)*Scale.quota n m L/z)-
      Scale.load 1 w (Scale.quota n m L)) ≤ 1/8 := by
  apply le_trans _ s.range.loads
  apply mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _)) _ (Real.exp_pos _).le
    (by positivity)
  apply Real.exp_le_exp.mpr
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold intensity
  apply le_trans (le_max_right _ _)
  exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (time w)])

variable (u : Window n m a z d w L Λ)
include u

theorem setup {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
    {H Z : Finset G} (ng : n = Fintype.card G) (hm : H.card = m) (zs : Z.card = z)
    (flat : Mixing.Good H (Few.spectral m w))
    (test : Append.limit H Z (Few.overlap n m z w)) :
    Setup (params n m z d w L) H Z (m ⌈/⌉ L) := by
  subst n m z
  have cap := Few.ceil_lower u.setting.lp H.card
  refine ⟨u.budget,by simp only [params]; rwa [mul_comm],flat,
    u.setting.range.mp.trans_le u.last,test,?_⟩
  simp only [params,Nat.cast_mul]
  exact one_load u.last_setting

theorem trial {b e e' : ℕ} (a' : ListRange m n d b e w L) (size : e' ≤ m+e) :
    ListWalk.Trial m n a b (Scale.quota n m L) (time w) (length n m d L) e'
      (Scale.load 1 w (Scale.quota n m L)) := by
  have q := u.setting.range
  have lists : Setting n m b w 1 L :=
    ⟨u.big,q.lo,by decide,by simpa using a'.many,a'.cap,u.setting.threshold,u.large,u.small⟩
  refine ⟨Nat.mul_pos q.mp q.qp,?_,q.loads,one_load lists⟩
  have low : 128*(time w+1)^2 ≤ a := by
    have le := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left q.steps 2)
    linarith only [le,u.lower,u.large,u.first,Nat.zero_le (w^2)]
  have ex := Nat.mul_le_mul_right (time w + length n m d L + 2)
    (Nat.mul_le_mul_left 128 size)
  have ex' := ex.trans a'.error
  have np := Nat.cast_pos (α:=ℝ) |>.mpr q.np
  have ap := Nat.cast_pos (α:=ℝ) |>.mpr q.nonempty
  have init : ((time w:ℝ)+1)^2/a ≤ 1/128 := by
    rw [div_le_div_iff₀ ap (by norm_num : (0:ℝ) < 128),one_mul,mul_comm]
    exact_mod_cast low
  have loss : ((time w:ℝ)+length n m d L+2)*(e'/(n:ℝ)) ≤ 1/128 := by
    rw [← mul_div_assoc,div_le_div_iff₀ np (by norm_num : (0:ℝ) < 128),one_mul]
    have cast : 128*(e':ℝ)*((time w:ℝ)+length n m d L+2) ≤ n := by exact_mod_cast ex'
    linarith only [cast]
  unfold ListWalk.rate errorRate
  linarith only [init,loss,show 0 ≤ e'/(n:ℝ) by positivity]

end ModularGame.Long.Window
