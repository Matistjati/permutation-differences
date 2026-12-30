import ModularGame.Long.ShortPlay

/-!
# Unconditional short-trial law, with acceptance for a good first pool
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Scale Virtual Matching

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M N : Matching I G} {x : I → G} {X : Finset I}
  {m w L Λ : ℕ}

namespace Short
variable [Nonempty ↥X]

def after (ok : N.Valid x) (s : Setting (Fintype.card G) m X.card w 1 L) (large : w^100 ≤ Λ)
    (eq : N.holes.card = m) (policy : Policy x X (Scale.quota (Fintype.card G) m L) (time w)) :
    Spin (Progress N x (m ⌈/⌉ L) (L*Λ) (Pay X w)) := by
  subst m
  exact play ok s large policy

theorem after_mass (ok : N.Valid x) (s : Setting (Fintype.card G) m X.card w 1 L) (large : w^100 ≤ Λ)
    (eq : N.holes.card = m) (policy : Policy x X (Scale.quota (Fintype.card G) m L) (time w)) :
    (after ok s large eq policy).mass =
      policy.rate (moment 256 w) (Scale.load 1 w (Scale.quota (Fintype.card G) m L)) (ratio 1 w) N := by
  subst m
  exact play_mass ok s large policy
end Short

def shortRun (ok : M.Valid x) (s : Short.Size M X w L) (large : w^100 ≤ Λ) :
    Spin (Outcome M x w (M.holes.card ⌈/⌉ L) (L*Λ) (Short.Pay X w)) :=
  haveI : Nonempty ↥X := (card_pos.mp s.range.nonempty).to_subtype
  let policy := (policy_exists x X (Short.Count M L) (time w)).some
  prepared (P:=fun _ => True) ok s.range.mp w (fun _ path _ =>
    Short.after (path.valid ok) s large (path.holes ok) policy)

theorem shortRun_probability [Fintype I] (ok : M.Valid x) (dis : Disjoint M.used X)
    (s : Short.Size M X w L) (large : w^100 ≤ Λ) (good : GoodPool x X (Short.Count M L)) :
    1/64 ≤ (shortRun ok s large).mass := by
  have : Nonempty ↥X := (card_pos.mp s.range.nonempty).to_subtype
  let policy := (policy_exists x X (Short.Count M L) (time w)).some
  obtain ⟨E,exc,thin⟩ := good
  apply (show (1:ℝ)/64 ≤ 105/512 by norm_num).trans
  apply (policy.success ok dis (s.range.conditions exc thin)).trans
  unfold shortRun prepared Spin.mixed
  dsimp only
  apply compare_shuffled
  intro N path
  rw [Spin.test,dite_eq_left path,Spin.test,dite_eq_left trivial]
  exact (Short.after_mass (path.valid ok) s large (path.holes ok) policy).symm.le

end ModularGame.Long
