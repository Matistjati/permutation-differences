import ModularGame.Reserve.Family

/-!
# Uniform continuation bounds for recursive calls

Even if the subroutines' output distributions depend on their run
times, every completed family has bounded continuation cost and the
same geometric upper bound on the chance of a timeout. We certify
both bounds for every subprobability law on the possible returns.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Matching Template Hierarchy

def returnCap (n L Λ : ℕ) : ℝ := 2*n + finalCap n L Λ

def Uniform (r : Report) (b : ℝ) :=
  ∀ t : ℕ, r.cost t ≤ b ∧ 1-(1/2:ℝ)^t ≤ r.done t

theorem correction_uniform {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {P : Problem G} {l : Law (State G)} (a : Accounting P l) :
    Uniform (correctionReport P l) (meanFee P l) := by
  let p := l.prob (finished P)
  have low : 1/2 ≤ p := a.chance
  have pos : 0 < p := by linarith
  have q : 0 ≤ 1-p := sub_nonneg.mpr (l.prob_le _)
  have fixed : fee P l + (1-p)*meanFee P l = meanFee P l := by
    change fee P l + (1-p)*(fee P l / p) = fee P l / p
    field_simp
    ring
  intro t
  change l.restart _ (fee P l) t ≤ _ ∧ 1-(1/2:ℝ)^t ≤ l.restart _ p t
  induction t with
  | zero =>
    have nn := l.nonneg
    have ep := l.prob_nonneg (finished P)
    simp only [Law.restart,pow_zero,sub_self,le_refl,and_true]
    unfold meanFee fee
    positivity
  | succ t ih =>
    rw [Law.restart,Law.restart]
    refine ⟨le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih.1 q)) fixed,?_⟩
    have le := mul_le_mul_of_nonneg_left ih.2 q
    have short := mul_le_mul_of_nonneg_right low (show (0:ℝ) ≤ (1/2:ℝ)^t by positivity)
    rw [pow_succ]
    change _ ≤ p + (1-p)*_
    linarith only [le,short]

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {S : Finset G}
  {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F} {K : AddSubgroup G} [Fintype K]

namespace Family
variable {d : Family h K} {p t : (G ⧸ K) → Equiv.Perm K} {r : Report}

theorem Returned.bound (run : d.Returned p t r) :
    Solves x r (returnCap (Fintype.card G) L Λ) ∧ Uniform r (returnCap (Fintype.card G) L Λ) := by
  obtain ⟨_,_,_,c,b,_,_,_,_,_,_,_,small,resolve,rfl⟩ := run
  obtain ⟨lim,eq,cap,out⟩ := resolve.result
  have sm : (c:ℝ) ≤ 2*Fintype.card G := by exact_mod_cast small
  refine ⟨⟨lim.add c,eq,add_le_add sm cap,out⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,q,rfl⟩ := resolve
  intro j
  obtain ⟨le,lo⟩ := correction_uniform q.account j
  exact ⟨add_le_add sm (le.trans cap),lo⟩

end Family
end ModularGame.Reserve
