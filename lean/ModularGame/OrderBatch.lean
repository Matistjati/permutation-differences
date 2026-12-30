import ModularGame.OrderProbability
import ModularGame.WalkBatch

/-!
# Realization for a given permutation and greedy scan

Keep any requested number of accepted proposals, up to the number
available. Every scan whose first segment is good meets the gain
bound. Only the proof needs to identify this first segment.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Samples
open Virtual Matching Flow.Split Endpoints

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {M : Matching I G} {x : I → G} {X : Finset I} {σ : Equiv.Perm G}
  {h k : G} {j Q d r B C : ℕ} {z : Experiment M x X Q j} {p : G → Offer I G}

structure Candidates (M : Matching I G) (x : I → G) (X : Finset I) (Q j C d : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X Q j) (p : G → Offer I G) :
    Prop where
  provenance : ∃ owner, Selection M x X Q j σ h z p owner
  pool : Pool M x h X p (surviving σ (values x X) h z) (j+1) d
  pos : 0 < (surviving σ (values x X) h z).card
  size : M.holes.card*Q ≤ 32*C*(surviving σ (values x X) h z).card

def score (M : Matching I G) (x : I → G) (X : Finset I) (Q j C d r : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X Q j) (p : G → Offer I G) :=
  if Candidates M x X Q j C d σ h z p then
    let E := surviving σ (values x X) h z
    packRate E M.holes (markedHoles M x h p) (conflicts M p E) r
  else 0

theorem score_nn (M : Matching I G) (x : I → G) (X : Finset I) (Q j C d r : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X Q j) (p : G → Offer I G) :
    0 ≤ score M x X Q j C d r σ h z p := by
  unfold score
  split
  · exact div_nonneg (sum_nonneg fun _ _ => div_nonneg
      (sum_nonneg fun _ _ => flag_nn _) (by positivity)) (by positivity)
  exact le_rfl

theorem Candidates.score_lower [Fintype I] (a : Candidates M x X Q j C d σ h z p)
    (ok : M.Valid x) (room : 4*(j+1) ≤ M.holes.card) (rp : 0 < r)
    (holes : ∀ χ ≠ 0, ‖Endpoints.spectrum M.holes χ‖^2 ≤ B)
    (budget : Budget (Fintype.card G) M.holes.card (M.holes.card*Q) B d (j+1) r) :
    3/8 ≤ score M x X Q j C d r σ h z p := by
  have hp : 0 < M.holes.card := by omega
  rw [score,ite_eq_left a]
  exact pack_rate a.pos hp (a.pool.good ok a.pos rp holes room hp
    (surviving_size ok h z σ) budget)

theorem Candidates.ordered [Nonempty I] (a : Candidates M x X Q j C d σ h z p)
    (ok : M.Valid x) (hp : 0 < M.holes.card) (r k)
    (π : Equiv.Perm ↥(Marks.remain (surviving σ (values x X) h z)
      M.holes (markedHoles M x h p) k)) :
    let E := surviving σ (values x X) h z
    let L := markedHoles M x h p
    let V := Marks.remain E M.holes L k
    let D := Marks.graph E M.holes L (conflicts M p E) k
    CleanOrder E M.holes L (conflicts M p E) r k π →
      (∃ A, After V D (firstSet V D π) A) ∧
      ∀ A, After V D (firstSet V D π) A → ∀ limit, ∀ S ⊆ A,
        S.card = min limit A.card → ∃ T N fee,
          Batch M N x h k X p E S T r (j+1) limit fee ∧
          sufficient (Fintype.card G) M.holes.card Q C r limit T.card := by
  intro E L V D clean
  refine ⟨clean_exists clean,?_⟩
  intro A run limit S sub size
  have result := clean_scan a.pos hp (Virtual.mirror M p E) clean run
  have chosen := (chosen_of_result a.pool.dis a.pool.ready result).restrict sub
  obtain ⟨T,N,fee,g⟩ := chosen.realize ok
  have inside := sub.trans result.sub
  have bound : limit ≤ 2*T.card ∨ E.card*M.holes.card ≤
      1024*Fintype.card G*(1+8*r)*T.card := by
    rcases le_total limit A.card with left | right
    · rw [min_eq_left left] at size
      exact Or.inl (size.symm.le.trans g.size)
    rw [min_eq_right right] at size
    right
    exact result.size.trans
      ((Nat.mul_le_mul_left _ (size.symm.le.trans g.size)).trans_eq (by ring))
  refine ⟨T,N,fee,⟨g,inside,size.le.trans (min_le_left _ _),
    g.consumption_bound (fun w hw => a.pool.short w (inside hw)),bound⟩,?_⟩
  rcases bound with left | right
  · exact Or.inl left
  right
  have enough : M.holes.card*Q ≤ 32*C*E.card := a.size
  linarith only [Nat.mul_le_mul_right M.holes.card enough,Nat.mul_le_mul_left (32*C) right]

end ModularGame.Samples
