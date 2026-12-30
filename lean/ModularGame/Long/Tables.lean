import ModularGame.Long.WindowSetup
import ModularGame.Long.WindowList
import ModularGame.Long.FlowAction

/-!
# Shared interfaces for the prepared trials
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Scale Smooth Matching Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M N : Matching I G} {x : I → G} {X Y Z : Finset I}
  {m a z d w L Λ j ℓ : ℕ}

def GoodPool (x : I → G) (X : Finset I) (d : ℕ) :=
  ∃ E, Exceptions (law (values x X)) E ∧ d*E.card ≤ 256*Fintype.card G

theorem Supply.mixed (s : Supply M x X Y Z) (path : Shuffled x M j N) :
    Supply N x X Y Z :=
  ⟨path.valid s.ok,s.distinct,s.left,s.right,by rw [path.same]; exact s.free⟩

omit [Fintype G] [DecidableEq G] in
theorem Supply.injective (s : Supply M x X Y Z) : Function.Injective (values x X) :=
  fun i j eq => Subtype.ext (s.distinct i.property j.property eq)

omit [DecidableEq I] in
theorem GoodPool.spread [Nonempty ↥X] (good : GoodPool x X d)
    (big : Fintype.card G < 2^w) (lo : 1024 ≤ w) (dm : d ≤ Fintype.card G) :
    ∃ E, Spread (law (values x X)) E (time w) ∧ (1+2*E.card)*d ≤ w * Fintype.card G := by
  obtain ⟨E,ex,card⟩ := good
  refine ⟨E,ex.spread (law_kernel _) (big.le.trans (Nat.pow_le_pow_right (by decide)
    (show w ≤ time w by unfold time; omega))),?_⟩
  linarith only [dm,card,Nat.mul_le_mul_right (Fintype.card G) lo,
    Nat.zero_le (Fintype.card G)]

abbrev ReadyAt (x : I → G) (Z : Finset I) (w : ℕ) (M N : Matching I G) :=
  Flat x M.holes.card w (Z.image x) N

abbrev Sizes (M : Matching I G) (x : I → G) (X Z : Finset I) (d w L Λ : ℕ) :=
  Window (Fintype.card G) M.holes.card X.card (Z.image x).card d w L Λ

omit [DecidableEq I] [AddCommGroup G] in
theorem local_sizes (u : Sizes M x X Z d w L Λ) (eq : N.holes.card = M.holes.card) :
    Sizes N x X Z d w L Λ := by
  unfold Sizes at *
  rwa [eq]

omit [DecidableEq I] in
theorem local_setup (u : Sizes M x X Z d w L Λ) (eq : N.holes.card = M.holes.card)
    (flat : ReadyAt x Z w M N) :
    Setup (params (Fintype.card G) M.holes.card (Z.image x).card d w L)
      N.holes (Z.image x) (M.holes.card ⌈/⌉ L) :=
  u.setup rfl eq rfl flat.1.1 flat.2

omit [DecidableEq I] in
theorem preparation_tail (ok : M.Valid x) (u : Sizes M x X Z d w L Λ) :
    Mixing.forecast x (fun N => flag (¬ ReadyAt x Z w M N))
      (Few.steps M.holes.card w) M ≤ 1/4 :=
  flat_tail ok u.setting.range.mp u.big u.setting.lo u.product

def relax {p D : ℕ} {pay : Finset I → Prop}
    (run : Spin (Progress M x ℓ p pay)) (le : p ≤ D) :
    Spin (Progress M x ℓ D pay) :=
  run.refine (fun _ q => q.mono le (fun _ h => h))

end ModularGame.Long
