import ModularGame.Template.Action

/-!
# The work earned by a successful trial

When no expensive installation is needed, a hit removes at least one
extra copy. A trial that ends the round early pays for all remaining
trials at once. The stopped debt is zero below the finishing threshold.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

namespace Scales
variable {n : ℕ} (C : Scales n)

def factor := 16*C.w
def cushion := C.factor * C.L * C.reserve * C.D
def inspect := 4*C.maxHoles*C.cap*C.p*(C.D+1)
def quote (t : ℕ) := t*C.inspect+n

theorem capPos : 0 < C.cap := by
  have := C.zp
  have := C.dp
  unfold cap
  positivity

theorem factorPos : 0 < C.factor := Nat.mul_pos (by decide) C.logPos

theorem pause_pay {t e k : ℕ} (time : t+1 ≤ C.D) (paid : e ≤ C.L*C.debt*k) :
    t*e + C.factor*e ≤ C.cushion*k := by
  have lo : t+C.factor ≤ C.factor*C.D := by
    have := Nat.mul_le_mul_left C.factor time
    rw [mul_add,mul_one] at this
    have := Nat.le_mul_of_pos_left t C.factorPos
    omega
  calc
    _ = (t+C.factor)*e := by ring
    _ ≤ C.factor*C.D*(C.L*C.debt*k) := Nat.mul_le_mul lo paid
    _ = C.factor*C.L*C.debt*C.D*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by unfold reserve; omega)))

theorem keep_pay {t e k : ℕ} (time : t+1 ≤ C.D) (le : e ≤ C.maxError)
    (win : 0 < k) : t*k + C.factor*e ≤ C.cushion*k := by
  have low : 1 ≤ C.factor*C.L := Nat.mul_pos C.factorPos C.positive
  have first : t*k ≤ C.factor*C.L*C.D*k :=
    Nat.mul_le_mul_right _ ((by omega : t ≤ C.D).trans (Nat.le_mul_of_pos_left _ low))
  have second := (Nat.mul_le_mul_left C.factor le).trans
    (Nat.le_mul_of_pos_right _ win)
  refine (Nat.add_le_add first second).trans ?_
  unfold cushion reserve maxError
  exact le_trans (le_of_eq (by ring :
    C.factor*C.L*C.D*k + C.factor*(2*C.L*C.D*C.Z)*k =
      C.factor*C.L*(2*C.Z+1)*C.D*k))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega))))

theorem no_pay {t k : ℕ} (time : t+1 ≤ C.D) : t*k ≤ C.cushion*k := by
  have low : 0 < C.factor*C.L*C.reserve :=
    Nat.mul_pos (Nat.mul_pos C.factorPos C.positive) (by unfold reserve; omega)
  exact Nat.mul_le_mul_right _ ((by omega : t ≤ C.D).trans (Nat.le_mul_of_pos_left _ low))
end Scales

universe u
variable {G : Type u} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M N : State G} {t : ℕ}

def bal (P : Problem G) (M : State G) : ℝ := due P M

theorem due_mono (e : N.error P.g ≤ M.error P.g) : due P N ≤ due P M := by
  unfold due
  split_ifs <;> omega

theorem bal_mono (e : N.error P.g ≤ M.error P.g) : bal P N ≤ bal P M :=
  Nat.cast_le.mpr (due_mono e)

theorem due_live (alive : P.L < M.error P.g) : due P M = M.error P.g := ite_eq_left alive

def Earns (P : Problem G) (M : State G) (t : ℕ) (l : Law (State G)) :=
  (t:ℝ)*bal P M ≤ P.cushion*(bal P M - l.mean (bal P))

def expected (P : Problem G) (M : State G) (t : ℕ) (win : Prop) :=
  (t:ℝ)*bal P M + ((P.factor:ℝ)*bal P M)*(if win then 1 else 0)

theorem stop_pay (alive : P.L < M.error P.g) (time : t+1 ≤ P.D)
    (stop : pause P M N) (win : Prop) :
    expected P M t win ≤ P.cushion*(bal P M - bal P N) := by
  have e := due_mono (stop.drop alive).le
  have paid : due P M ≤ P.L*P.debt*(due P M - due P N) := by
    unfold pause at stop
    rw [due_live alive]
    exact stop.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
      (show due P N ≤ N.error P.g by unfold due; split <;> omega) _))
  have le : (t:ℝ)*bal P M + (P.factor:ℝ)*bal P M ≤
      P.cushion*(bal P M-bal P N) := by
    unfold bal
    rw [← Nat.cast_sub e]
    exact_mod_cast P.pause_pay time paid
  unfold expected
  split
  · rwa [mul_one]
  rw [mul_zero]
  exact le_trans (add_le_add le_rfl (by unfold bal; positivity)) le

theorem cont_pay (ok : Within P M) (alive : P.L < M.error P.g)
    (time : t+1 ≤ P.D) (mono : N.error P.g ≤ M.error P.g)
    {win : Prop} (hit : win → N.error P.g < M.error P.g)
    {l : Law (State G)} (earn : Earns P N t l) :
    expected P M t win ≤ P.cushion*(bal P M - l.mean (bal P)) := by
  have e := due_mono mono
  have a : (t:ℝ)*(bal P M-bal P N) +
      ((P.factor:ℝ)*bal P M)*(if win then 1 else 0) ≤
      P.cushion*(bal P M-bal P N) := by
    unfold bal
    rw [← Nat.cast_sub e]
    split
    next h =>
      rw [mul_one]
      have pos : 0 < due P M - due P N := by
        have := hit h
        rw [due_live alive]
        unfold due
        split <;> omega
      exact_mod_cast P.keep_pay time (show due P M ≤ P.maxError by rw [due_live alive]; exact ok.err) pos
    rw [mul_zero,add_zero]
    exact_mod_cast P.no_pay (k:=due P M-due P N) time
  unfold expected
  unfold Earns at earn
  linarith only [a,earn]

theorem combined {α : Type u} {l : Law α} {win : α → Prop}
    (prob : 1 ≤ P.factor*l.prob win) {child : α → Law (State G)}
    (each : ∀ a, expected P M t (win a) ≤ P.cushion*(bal P M - (child a).mean (bal P))) :
    Earns P M (t+1) (l.bind child) := by
  unfold expected at each
  have avg := l.mono fun a _ => each a
  rw [Law.add,Law.mean_const,Law.scale,Law.scale,Law.sub,Law.mean_const] at avg
  have pos : 0 ≤ bal P M := Nat.cast_nonneg _
  have low := mul_le_mul_of_nonneg_right prob pos
  unfold Law.prob at low
  unfold Earns
  rw [Law.mean_bind,Nat.cast_add,Nat.cast_one]
  linarith only [avg,low]

end ModularGame.Template
