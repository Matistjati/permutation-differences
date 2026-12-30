import ModularGame.WalkPolicy
import ModularGame.BlockExpectation

/-!
# Success probability of one complete short-walk trial

Average over the random path reversals, reflected starting points,
independent label packets, second reflection from an endpoint-hole
draw, and a uniform greedy order. The completion and representative
selection policy can be arbitrary subject to the given timing.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Virtual Matching Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {X : Finset I}
  [Nonempty ↥X] {w j Q m d r C : ℕ}

theorem Policy.after_prep (a : Policy x X Q j) (ok : M.Valid x)
    (dis : Disjoint M.used X) (c : Conditions x X M.holes.card w Q j C d r)
    (prep : Mixing.Prepared M x (Few.spectral M.holes.card w)) :
    15/64 ≤ a.rate C d r M := by
  let σ := a.complete M
  let R := M.vacant x
  let loss (h : G) (z : Experiment M x X Q j) := flag (¬ Ready σ (values x X) h z C d)
  let gain (h : G) (z : Experiment M x X Q j) :=
    score M x X Q j C d r σ h z (a.propose M h z)
  have line (h : G) (z : Experiment M x X Q j) : 3/8 ≤ gain h z + (3/8)*loss h z := by
    by_cases ready : Ready σ (values x X) h z C d
    · have good := a.candidates ok dis c.mp c.qp ready
      rw [show loss h z = 0 from flag_not (not_not.mpr ready),mul_zero,add_zero]
      exact good.score_lower ok c.room c.rp prep.1 c.budget
    rw [show loss h z = 1 from flag_of ready,mul_one]
    exact le_add_of_nonneg_left (score_nn _ _ _ _ _ _ _ _ _ _ _ _)
  have mean := mono (fun h => mono (line h))
  simp only [constant,add,scale] at mean
  obtain ⟨D,few,energy⟩ := c.energy
  have bad : avg (fun h => avg (loss h)) ≤ 3/8 := by
    have mp := c.mp
    have qp := c.qp
    have cp := c.cp
    exact spread_success few prep.2 (Nat.cast_nonneg _)
      (by rw [ok.card_vacant]; positivity) (by positivity)
      (by rw [ok.card_vacant]; exact energy)
      (by rw [ok.card_vacant,Fintype.card_coe]; exact c.losses)
      (by rw [ok.card_vacant,Fintype.card_coe]; exact c.loads) σ
  change 15/64 ≤ avg (fun h => avg (gain h))
  linarith only [bad,mean]

theorem Policy.success (a : Policy x X Q j) (ok : M.Valid x) (dis : Disjoint M.used X)
    (c : Conditions x X M.holes.card w Q j C d r) :
    105/512 ≤ Mixing.forecast x (a.rate C d r) (Few.steps M.holes.card w) M := by
  let B := Few.spectral M.holes.card w
  let steps := Few.steps M.holes.card w
  let bad (N : Matching I G) := flag (¬ Mixing.Prepared N x B)
  have bound (N : Matching I G) (valid : N.Valid x) (used : N.used = M.used) :
      15/64 ≤ a.rate C d r N + (15/64)*bad N := by
    have same : N.holes.card = M.holes.card := by
      rw [valid.card_holes,ok.card_holes,used]
    by_cases prep : Mixing.Prepared N x B
    · rw [show bad N = 0 from flag_not (not_not.mpr prep),mul_zero,add_zero]
      exact a.after_prep (w:=w) valid (by rwa [used]) (by rwa [same]) (by rwa [same])
    rw [show bad N = 1 from flag_of prep,mul_one]
    exact le_add_of_nonneg_left (a.rate_nn _ _ _ _)
  have mean := Append.compare_used ok bound steps
  rw [Append.forecast_const ok c.mp,Mixing.forecast_add,Block.linear] at mean
  have prep : Mixing.forecast x bad steps M ≤ 1/8 := preparation ok c.mp c.big c.lo
  change 105/512 ≤ Mixing.forecast x (a.rate C d r) steps M
  linarith only [mean,prep]

end ModularGame.Samples
