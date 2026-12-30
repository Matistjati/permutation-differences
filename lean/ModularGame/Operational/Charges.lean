import ModularGame.Long.Charge
import ModularGame.Operational.Routing

/-!
# Relating the routing and two-reflection traces to the trial charge

The first term is the mean cost of the same preparation law. The
subsequent inequalities hold at every prepared state, including
unsuccessful routing attempts and rejected gains.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Long Matching Virtual

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M P N : Matching I G} {x : I → G} {w L d Λ flowFee fee : ℕ}

def spent (x : I → G) (M : Matching I G) (w L fee flowFee : ℕ) :=
  Mixing.cost x (Few.steps M.holes.card w) M +
    ((M.holes.card*Short.Count M L*(Scale.time w+1):ℕ):ℝ) + fee + flowFee

theorem fee_bound (x : I → G) (M : Matching I G) (w L : ℕ)
    (reflection : fee ≤ 3*Fintype.card G)
    (extra : flowFee ≤ Long.allowance (Fintype.card G) (M.holes.card*Short.Count M L) L w) :
    spent x M w L fee flowFee ≤ trialCharge x M w L L := by
  unfold spent trialCharge Samples.charge
  exact add_le_add (add_le_add le_rfl (by exact_mod_cast reflection)) (Nat.cast_le.mpr extra)

variable {D : Finset G} {X Y Z : Finset I} {h k : G}
  {σ : Equiv.Perm G} {T S : Finset G} [DecidableEq I] {p : G → Offer I G}

theorem reflection (ok : P.Valid x) (g : Gain P N x h k Y p S T fee) :
    fee ≤ 3*Fintype.card G := g.work.trans (Nat.mul_le_mul_left _ ok.card_used_le)

omit [DecidableEq I] [DecidableEq G] [AddCommGroup G] in
theorem budget_bound (A : Blocking.Data G) (few : A.D.card ≤ w) (short : A.C ≤ L) :
    A.budget ≤ Long.allowance (Fintype.card G) A.F L w := by
  have sq : (A.D.card+2)^2 ≤ 4*(w+1)^2 := by
    have le := Nat.pow_le_pow_left (show A.D.card+2 ≤ 2*(w+1) by omega) 2
    simpa [mul_pow] using le
  have le := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left A.F short)
    (Fintype.card G)) sq
  unfold Blocking.Data.budget Blocking.Data.factor Long.allowance
  linarith only [le,Nat.zero_le ((Fintype.card G+A.F*L)*(w+1)^2)]

omit [DecidableEq I] in
theorem routing_bound (ok : M.Valid x) (u : Sizes M x X Z d w L Λ)
    (few : D.card ≤ w) (path : Shuffled x M (Few.steps M.holes.card w) P)
    (z : Draws ↥X (P.vacant x) (Short.Count M L) (Scale.time w))
    {bp : 0 < w^6} {cp : 0 < length (Fintype.card G) M.holes.card d L*w^10}
    (run : Routing (Blocking.trial D σ (values x X) h z bp cp)) :
    run.spent ≤ Long.allowance (Fintype.card G) (M.holes.card*Short.Count M L) L w := by
  have eq := (path.valid ok).card_vacant.trans (path.holes ok)
  have short : length (Fintype.card G) M.holes.card d L*w^10 ≤ L := by
    have le := u.marks
    rw [mul_assoc 32] at le
    omega
  have fp : 0 < (P.vacant x).card * Short.Count M L := by
    rw [eq]
    exact Nat.mul_pos u.setting.range.mp u.setting.range.qp
  apply (run.cost_bound fp).trans
  exact (budget_bound (Blocking.trial D σ (values x X) h z bp cp) few short).trans_eq
    (congrArg (fun m => Long.allowance (Fintype.card G) (m*Short.Count M L) L w) eq)

theorem flow_charge (ok : M.Valid x) (u : Sizes M x X Z d w L Λ)
    (few : D.card ≤ w) (path : Shuffled x M (Few.steps M.holes.card w) P)
    (z : Draws ↥X (P.vacant x) (Short.Count M L) (Scale.time w))
    {bp : 0 < w^6} {cp : 0 < length (Fintype.card G) M.holes.card d L*w^10}
    (run : Routing (Blocking.trial D σ (values x X) h z bp cp))
    (made : fee=0 ∨ Gain P N x h k Y p S T fee) :
    spent x M w L fee run.spent ≤ trialCharge x M w L L ∧
      trialCharge x M w L L ≤ Fintype.card G*(Λ:ℝ) := by
  refine ⟨fee_bound x M w L ?_ (routing_bound ok u few path z run),
    trialCharge_le ok u.setting u.slack le_rfl⟩
  rcases made with rfl|g
  · exact Nat.zero_le _
  exact reflection (path.valid ok) g

end ModularGame.Operational
