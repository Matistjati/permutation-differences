import ModularGame.Operational.Finale
import ModularGame.Operational.Prepare
import ModularGame.Operational.Robust
import ModularGame.Long.FlowRun

/-!
# Generator trials with unrestricted routing

The blocking run processes the actual surviving packets. Its
simplified paths proceed to the final draws even if the cutoff
was reached before the target value.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Scale Smooth Matching Flow.Split Long

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M N : Matching I G} {x : I → G}
  {X Y Z : Finset I} {w L Λ d : ℕ} {D : Finset G}

namespace Generating

variable {σ : Equiv.Perm G} {j F B C Q ℓ price : ℕ} {A : ℝ} {t : Params}

def deliver (mp : 0 < M.holes.card) (price : ℕ)
    (a : Routed.Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (h : G) (z : Draws ↥X (M.vacant x) Q j) (bp : 0 < B) (cp : 0 < C)
    (run : Routing (Blocking.trial D σ (values x X) h z bp cp)) :
    Spin (Progress M x ℓ price (ticket X Z (fun _ : Unit => Y) j)) :=
  let paths := run.paths (M.vacant x)
  let assoc := (Routed.associate paths).choose_spec
  Finale.batch mp price (Routed.inputs assoc paths a s ext)

theorem deliver_mass (mp : 0 < M.holes.card)
    (a : Routed.Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (h : G) (z : Draws ↥X (M.vacant x) Q j) (bp : 0 < B) (cp : 0 < C)
    (run : Routing (Blocking.trial D σ (values x X) h z bp cp))
    (cap : 8*(M.vacant x).card*C ≤ (M.vacant x).card*Q)
    (room : Routed.Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j B C A)
    (setup : Setup t M.holes (Z.image x) ℓ) (le : t.price ≤ price)
    (good : Robust σ (values x X) D B C A t.d h z) :
    9/64 ≤ (deliver mp price a s ext h z bp cp run).mass := by
  let V : Multiset (Journey D σ) := Long.clear (kept run.walks C) (M.vacant x)
  have old : Paths (available σ (values x X) h z) D (M.vacant x) run.value B C σ V :=
    run.paths (M.vacant x)
  have ok : Paths (available σ (values x X) h z) D (M.vacant x)
      (((M.vacant x).card*Q+1)/2) B C σ V := (good.2.2 bp cp run) ▸ old
  have enough : (M.vacant x).card*Q ≤ 4*V.card := by
    have size : 3*(((M.vacant x).card*Q+1)/2) ≤ 4*(V.card + (M.vacant x).card*C) := ok.many
    rw [mul_assoc] at cap
    omega
  exact Finale.batch_mass mp (Routed.inputs (Routed.associate old).choose_spec old a s ext)
    (Routed.enough a ok enough (Routed.associate old).choose_spec.inj good.1
      (by simpa only [Fintype.card_coe] using good.2.1) room (s.ok.card_vacant).symm)
    setup le

variable [Nonempty ↥X]

def play (mp : 0 < M.holes.card) (price j : ℕ)
    (a : Routed.Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (fp : 0 < (M.vacant x).card*Q) (bp : 0 < B) (cp : 0 < C) :
    Spin (Progress M x ℓ price (ticket X Z (fun _ : Unit => Y) j)) :=
  Spin.draw fun u : G × Draws ↥X (M.vacant x) Q j =>
    deliver mp price a s ext u.1 u.2 bp cp (route _ fp)

theorem play_mass (mp : 0 < M.holes.card)
    (a : Routed.Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (fp : 0 < (M.vacant x).card*Q) (bp : 0 < B) (cp : 0 < C)
    (cap : 8*(M.vacant x).card*C ≤ (M.vacant x).card*Q)
    (room : Routed.Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j B C A)
    (setup : Setup t M.holes (Z.image x) ℓ) (le : t.price ≤ price)
    (chance : avg (fun h => avg (fun z : Draws ↥X (M.vacant x) Q j =>
      flag (¬ Robust σ (values x X) D B C A t.d h z))) ≤ 3/4) :
    9/256 ≤ (play mp price j a s ext fp bp cp).mass := by
  have line : avg (fun u : G × Draws ↥X (M.vacant x) Q j =>
      flag (¬ Robust σ (values x X) D B C A t.d u.1 u.2)) ≤ 3/4 := by
    rw [Samples.product]
    exact chance
  rw [show (9:ℝ)/256 = 9/64*(1-3/4) by norm_num]
  apply Spin.lower _ (by norm_num) _ line
  intro u good
  exact deliver_mass mp a s ext u.1 u.2 bp cp _ cap room setup le good

end Generating
end ModularGame.Operational
