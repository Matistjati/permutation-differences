import ModularGame.Long.FlowRecords

/-!
# A complete trial from the generator reserves

The deterministic choices of an integral flow and an injection
into the surviving packets can be made after sampling. Every such
choice satisfies the same estimate.
-/
open Finset
noncomputable section
namespace ModularGame.Long.Routed
open Samples Matching Flow.Split

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M : Matching I G} {x : I → G} {σ : Equiv.Perm G}
  {X Y Z : Finset I} {D : Finset G} {j F B C Q ℓ : ℕ} {A : ℝ} {t : Params}

def take (a : Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (room : Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j B C A)
    (setup : Setup t M.holes (Z.image x) ℓ) (h : G) (z : Draws ↥X (M.vacant x) Q j)
    (ready : FlowReady σ (values x X) D B C A t.d h z) :
    Spin (Progress M x ℓ t.price (ticket X Z (fun _ : Unit => Y) j)) :=
  let b := ready.2.2.choose_spec
  let assoc := (associate b.1).choose_spec
  Series.applyBatch (inputs assoc b.1 a s ext)
    (enough a b.1 b.2.1 assoc.inj ready.1
      (by simpa only [Fintype.card_coe] using ready.2.1) room (s.ok.card_vacant).symm) setup

theorem take_prob (a : Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (room : Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j B C A)
    (setup : Setup t M.holes (Z.image x) ℓ) (h : G) (z : Draws ↥X (M.vacant x) Q j)
    (ready : FlowReady σ (values x X) D B C A t.d h z) :
    9/64 ≤ (take a s ext room setup h z ready).mass := by
  unfold take
  exact Series.batch_prob _ _ _

variable [Nonempty ↥X]

def play (a : Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (room : Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j B C A)
    (setup : Setup t M.holes (Z.image x) ℓ) :
    Spin (Progress M x ℓ t.price (ticket X Z (fun _ : Unit => Y) j)) :=
  Spin.draw (fun q : G × Draws ↥X (M.vacant x) Q j =>
    Spin.test (FlowReady σ (values x X) D B C A t.d q.1 q.2)
      (take a s ext room setup q.1 q.2))

theorem flow_batch (a : Copies x Y D ℓ (4*C)) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (room : Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j B C A)
    (setup : Setup t M.holes (Z.image x) ℓ)
    (chance : avg (fun h => avg (fun z : Draws ↥X (M.vacant x) Q j =>
      flag (¬ FlowReady σ (values x X) D B C A t.d h z))) ≤ 1/2) :
    9/128 ≤ (play a s ext room setup).mass := by
  have line : avg (fun q : G × Draws ↥X (M.vacant x) Q j =>
      flag (¬ FlowReady σ (values x X) D B C A t.d q.1 q.2)) ≤ 1/2 := by
    rw [Samples.product]
    exact chance
  rw [show (9:ℝ)/128 = 9/64*(1-1/2) by norm_num]
  unfold play
  apply Spin.test_lower _ (by norm_num) _ line
  intro q hq
  exact take_prob a s ext room setup q.1 q.2 hq

end ModularGame.Long.Routed
