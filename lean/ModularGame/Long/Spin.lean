import ModularGame.Support.Moment
import ModularGame.WalkRestart

/-!
# Success laws for finite trials

The probability of successful outcomes and their unnormalized
continuation are computed together. A rejection contributes zero
to both. A successful outcome must satisfy the stated predicate.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long
open Samples Support

structure Spin {A : Type*} (valid : A → Prop) where
  mass : ℝ
  next : (A → ℝ) → ℝ
  nn : 0 ≤ mass
  le : mass ≤ 1
  moment : Moment valid mass next

namespace Spin
variable {A J : Type*} {valid valid' : A → Prop}

def reject (valid : A → Prop) : Spin valid :=
  ⟨0,fun _ => 0,le_rfl,zero_le_one,Moment.zero _⟩

def accept {a : A} (h : valid a) : Spin valid :=
  ⟨1,fun u => u a,zero_le_one,le_rfl,Moment.point h⟩

def refine (run : Spin valid) (h : ∀ a, valid a → valid' a) : Spin valid' :=
  ⟨run.mass,run.next,run.nn,run.le,run.moment.constant,
    fun le => run.moment.mono (fun a ha => le a (h a ha)),
    run.moment.plus,run.moment.scale,fun m => run.moment.tends (fun a ha => m a (h a ha))⟩

def test (P : Prop) (branch : P → Spin valid) : Spin valid :=
  if h : P then branch h else reject valid

def event (P : Prop) (out : P → ∃ a, valid a) : Spin valid :=
  test P (fun h => accept (Classical.choose_spec (out h)))

theorem event_mass (P : Prop) (out : P → ∃ a, valid a) : (event P out).mass = flag P := by
  by_cases h : P <;> simp [event,test,h,flag,accept,reject]

variable [Fintype J] [Nonempty J]

def draw (run : J → Spin valid) : Spin valid :=
  ⟨avg (fun j => (run j).mass),fun u => avg (fun j => (run j).next u),
    div_nonneg (sum_nonneg fun j _ => (run j).nn) (by positivity),
    avg_le_one _ (fun j => (run j).le),
    Moment.avg (p:=fun j => (run j).mass) (eval:=fun j => (run j).next)
      (fun j => (run j).moment)⟩

theorem lower {P : J → Prop} (run : J → Spin valid) {r q : ℝ}
    (rp : 0 ≤ r) (good : ∀ j, P j → r ≤ (run j).mass)
    (tail : avg (fun j => flag (¬ P j)) ≤ q) :
    r*(1-q) ≤ (draw run).mass := by
  have line (j : J) : r ≤ (run j).mass + r*flag (¬ P j) := by
    by_cases h : P j
    · simpa [h,flag] using good j h
    simpa [h,flag] using (run j).nn
  have le := mono line
  rw [constant,Samples.add,scale] at le
  change _ ≤ avg (fun j => (run j).mass)
  linarith only [le,mul_le_mul_of_nonneg_left tail rp]

theorem test_lower {P : J → Prop} (branch : ∀ j, P j → Spin valid) {r q : ℝ}
    (rp : 0 ≤ r) (good : ∀ j h, r ≤ (branch j h).mass)
    (tail : avg (fun j => flag (¬ P j)) ≤ q) :
    r*(1-q) ≤ (draw (fun j => test (P j) (branch j))).mass := by
  apply lower _ rp _ tail
  intro j hj
  rw [test,dite_eq_left hj]
  exact good _ _

end Spin
end ModularGame.Long
