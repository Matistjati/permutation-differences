import ModularGame.Long.Charged
import ModularGame.Long.Charge
import ModularGame.Reserve.Actual

/-!
# Charging every attempted short, generator, and list trial

Reserve the full length L for all three variants. This includes
failed trials and the possibility that the initial pool is poor.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Long

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {k w Λ L F : ℕ} {a : Depot I} {x : I → G} {s : Phase I G} {Y : Finset Idx}

def attemptCharge (x : I → G) (w L : ℕ) (s : Phase I G) :=
  trialCharge x s.Q w L L

variable [Nonempty I] {good : Prop} {p c : ℝ}

theorem Performed.charge {R : Matching I G → Prop} {trial : Spin R}
    (act : Performed a x F L w Λ s Y R trial) :
    0 ≤ attemptCharge x w L s ∧ attemptCharge x w L s ≤ Fintype.card G*(Λ:ℝ) := by
  refine ⟨trialCharge_nn _ _ _ _ _,?_⟩
  cases act with
  | short ok _ u large => exact trialCharge_le ok u large le_rfl
  | flow _ _ _ _ sup u => exact trialCharge_le sup.ok u.setting u.slack le_rfl
  | lists _ _ _ _ sup u => exact trialCharge_le sup.ok u.setting u.slack le_rfl

theorem charged_bound
    (r : (controller a x F L w Λ good (Performed a x F L w Λ)).Charged (attemptCharge x w L) s k p c) :
    0 ≤ c ∧ c ≤ (k:ℝ)*(Fintype.card G*Λ) := by
  apply r.bound (by positivity)
  intro state R t can
  obtain ⟨_,_,act,_⟩ := can
  exact act.charge

theorem charged
    (r : (controller a x F L w Λ good (Performed a x F L w Λ)).Run s k p) :
    ∃ c, (controller a x F L w Λ good (Performed a x F L w Λ)).Charged
      (attemptCharge x w L) s k p c ∧ 0 ≤ c ∧ c ≤ (k:ℝ)*(Fintype.card G*Λ) := by
  obtain ⟨v,hv⟩ := r.charged (attemptCharge x w L)
  exact ⟨v,hv,charged_bound hv⟩

end ModularGame.Reserve
