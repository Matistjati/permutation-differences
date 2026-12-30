import ModularGame.Template.Blocks

/-!
# Work of the restart algorithm

We count the proved path tolls, a full installation budget at most
once per round, and a trial scan allowance for all choices of a
template, a first label and an unused destination. A linear allowance
per round covers setup. These are mathematical work counters.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Template
open Hierarchy

def roundFactor (w Z : ℕ) := 10 + 16*w + 16*(2+2*w)*Z
def blockFactor (w Z : ℕ) := 512*w^2*(loss (8192*w^2) (8*Z) w + 2*Z + 1)
def overhead (w Z : ℕ) := 2*(blockFactor w Z*roundFactor w Z + 1) + (5+2*w)

namespace Scales
variable {n : ℕ} (C : Scales n)

def setUp := n*(C.rounds+1)
def finish := (C.maxHoles + 2*C.L+1)*n
def whole := 2*(C.budget+C.setUp) + C.finish

theorem scans :
    C.D*C.inspect ≤ 16*(2+2*C.w)*C.Z*n := by
  have tight : C.D*(C.D+1) ≤ C.L^2 := by
    have le := C.small
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    C.D*C.inspect ≤ C.D*(4*C.maxHoles*C.cap*C.L*(C.D+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ C.pool_le))
    _ = 8*(2+2*C.w)*C.Z*C.D*C.L^2*(C.D*(C.D+1)) := by unfold maxHoles cap; ring
    _ ≤ 8*(2+2*C.w)*C.Z*C.D*C.L^2*C.L^2 := Nat.mul_le_mul_left _ tight
    _ = 8*(2+2*C.w)*C.Z*(C.D*C.L^4) := by ring
    _ ≤ 8*(2+2*C.w)*C.Z*(2*n) := Nat.mul_le_mul_left _ C.lo
    _ = _ := by ring

theorem rounds_eq : C.rounds = blockFactor C.w C.Z*C.L := by
  unfold rounds blockFactor charge reserve debt A W
  ring

theorem round_le : C.round+n ≤ roundFactor C.w C.Z*n := by
  unfold round attempt quote roundFactor
  linarith only [C.scans]

theorem budget_le : C.budget+C.setUp ≤ (blockFactor C.w C.Z*roundFactor C.w C.Z+1)*n*C.L := by
  calc
    _ = C.rounds*(C.round+n)+n := by unfold budget setUp; ring
    _ ≤ C.rounds*(roundFactor C.w C.Z*n)+n*C.L :=
      Nat.add_le_add (Nat.mul_le_mul_left _ C.round_le) (Nat.le_mul_of_pos_right _ C.positive)
    _ = _ := by rw [C.rounds_eq]; ring

theorem finish_le : C.finish ≤ (5+2*C.w)*n*C.L := by
  unfold finish maxHoles
  rw [mul_right_comm (5+2*C.w)]
  apply Nat.mul_le_mul_right
  have := C.positive
  rw [add_mul,add_mul]
  omega

theorem whole_le : C.whole ≤ overhead C.w C.Z*n*C.L := by
  unfold whole overhead
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ C.budget_le) C.finish_le).trans
    (le_of_eq (by ring))
end Scales

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {l : Law (State G)}

/-- The final finishing allowance is spent only after a successful block. -/
def fee (P : Problem G) (l : Law (State G)) :=
  l.cost + P.setUp + l.prob (finished P)*P.finish

def meanFee (P : Problem G) (l : Law (State G)) := fee P l / l.prob (finished P)

structure Accounting (P : Problem G) (l : Law (State G)) : Prop where
  chance : 1/2 ≤ l.prob (finished P)
  success : Tendsto (l.restart (finished P) (l.prob (finished P))) atTop (nhds 1)
  expected : Tendsto (l.restart (finished P) (fee P l)) atTop (nhds (meanFee P l))
  bound : meanFee P l ≤ (overhead P.w P.Z:ℝ)*Fintype.card G*P.L

theorem accounting (ok : Within P M) (run : BlockRun P M l) : Accounting P l := by
  have low := BlockRun.success ok run
  have pos : 0 < l.prob (finished P) := by linarith
  refine ⟨low,l.succeeds _ pos,l.restart_limit _ pos _,?_⟩
  have price : l.cost ≤ P.budget := by
    rw [Scales.budget,Nat.cast_mul]
    exact (run.average ok).work
  have le : meanFee P l ≤ P.whole := by
    rw [meanFee,div_le_iff₀ pos]
    unfold Scales.whole fee
    push_cast
    have a := mul_le_mul_of_nonneg_right low
      (show 0 ≤ (P.budget:ℝ)+P.setUp from by positivity)
    linarith only [a,price]
  exact le.trans (by exact_mod_cast P.whole_le)

end ModularGame.Template
