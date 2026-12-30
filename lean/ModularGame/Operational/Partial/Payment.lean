import ModularGame.Operational.Partial.Commit

/-!
# Work and sample allowances for every realized cap

These estimates apply before testing the gain. In particular a
realization discarded for inadequate gain still fits the allowance.
-/
open Finset
noncomputable section
namespace ModularGame.Operational.Early
open Virtual Samples Scale

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {X : Finset I}
  {w Q R j : ℕ} {h k : G} {A : Finset G} {p : G → Offer I G}

theorem Kept.paid (a : Kept M x h k X p A R) (ok : M.Valid x)
    (B : Matching I G) (same : M.holes.card=B.holes.card) (Q j w : ℕ) :
    Mixing.cost x (Few.steps B.holes.card w) B +
        ((M.holes.card*Q*(j+1):ℕ):ℝ) + a.fee ≤ Samples.charge x B Q j w := by
  have limit := a.run.work.trans (Nat.mul_le_mul_left 3 ok.card_used_le)
  rw [same,Samples.charge]
  exact add_le_add le_rfl (by exact_mod_cast limit)

theorem Kept.samples (a : Kept M x h k X p A R) {σ : Equiv.Perm G}
    {z : Experiment M x X Q j} {owner : G → Index (M.vacant x) Q}
    (sel : Selection M x X Q j σ h z p owner) (sub : A ⊆ surviving σ (values x X) h z) :
    (consumed p a.S a.T).card ≤ (M.holes.card-R)*(j+1) := by
  have short (v : G) (hv : v ∈ a.S) : (p v).steps.length+1 ≤ j+1 :=
    Nat.succ_le_succ (sel.chosen v (sub (a.sub hv))).2.2.1
  exact (a.run.consumption_bound short).trans
    (Nat.mul_le_mul_right _ (a.size.le.trans (min_le_left _ _)))

end ModularGame.Operational.Early
