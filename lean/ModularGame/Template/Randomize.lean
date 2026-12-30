import ModularGame.Template.Law
import ModularGame.Flips
import ModularGame.DualReflection

/-!
# Realising the mixing estimates on the actual finite tree of flips
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Mixing
universe u

variable {G I : Type u} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {Q T : Matching I G} {x : I → G} {k : ℕ}

def randomize (x : I → G) : ℕ → Matching I G → Law (Matching I G)
  | 0,Q => .atom Q
  | k+1,Q => if h : 0 < (events Q).card then .draw _ _ h
      (fun z => .spend (Q.path x z.1 z.2).card (by positivity)
        (randomize x k (swap Q x z))) else .atom Q

theorem steps_trace (ok : Q.Valid x) (pos : 0 < Q.holes.card)
    (h : (randomize x k Q).reaches T) : ∃ c, Few.Flips x Q k T c := by
  induction k generalizing Q with
  | zero =>
    rw [randomize,Law.reaches] at h
    subst T
    exact ⟨_,.nil Q⟩
  | succ k ih =>
    rw [randomize,dite_eq_left (Nat.cast_pos.mp (event_pos pos)),Law.reaches] at h
    obtain ⟨z,hz,h⟩ := h
    obtain ⟨_,trace⟩ := ih (swap_valid ok hz) (by rwa [swap_size ok hz]) h
    exact ⟨_,.step hz trace⟩

theorem steps_mean (ok : Q.Valid x) (pos : 0 < Q.holes.card)
    (k : ℕ) (f : Matching I G → ℝ) :
    (randomize x k Q).mean f = forecast x f k Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [randomize,dite_eq_left (Nat.cast_pos.mp (event_pos pos)),Law.mean,forecast]
    refine congrArg (· / ((events Q).card:ℝ)) (sum_congr rfl fun z hz => ?_)
    exact ih (swap_valid ok hz) (by rwa [swap_size ok hz])

theorem steps_cost (ok : Q.Valid x) (pos : 0 < Q.holes.card) (k : ℕ) :
    (randomize x k Q).cost = cost x k Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [randomize,dite_eq_left (Nat.cast_pos.mp (event_pos pos)),Law.cost,cost]
    refine congrArg (· / ((events Q).card:ℝ)) (sum_congr rfl fun z hz => ?_)
    rw [Law.cost,ih (swap_valid ok hz) (by rwa [swap_size ok hz])]

end ModularGame.Template
