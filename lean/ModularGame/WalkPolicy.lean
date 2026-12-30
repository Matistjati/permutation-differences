import ModularGame.OrderBatch
import ModularGame.PreparedWalk

/-!
# Choices left to the implementation of a short-walk trial

The completion is fixed before sampling. The policy may select any
loop-erased representative for each distinct surviving endpoint.
Numerical assumptions are collected separately from these choices.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Virtual Matching Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {X : Finset I}
  {w j Q m d r C : ℕ}

structure Conditions (x : I → G) (X : Finset I) (m w Q j C d r : ℕ) : Prop where
  big : Fintype.card G < 2^w
  lo : 16 ≤ w
  room : 4*(j+1) ≤ m
  qp : 0 < Q
  rp : 0 < r
  cp : 0 < C
  budget : Budget (Fintype.card G) m (m*Q) (Few.spectral m w) d (j+1) r
  time : Fintype.card G ≤ 2^j
  energy : ∃ D, Smooth.Spread (law (values x X)) D j ∧
    (Q:ℝ)^2 * ((m^2 + Few.spectral m w*(1+2*D.card))/(Fintype.card G:ℝ)) +
        m*Q ≤ C*(m*(Q:ℝ))
  losses : errorRate j m (Fintype.card G) X.card ≤ 1/16
  loads : (X.card + (Fintype.card G:ℝ)) *
      Real.exp (2*intensity m X.card Q j-d) ≤ 1/8

theorem Conditions.mp (c : Conditions x X m w Q j C d r) : 0 < m := by
  have := c.room
  omega

variable [DecidableEq I]

structure Policy (x : I → G) (X : Finset I) (Q j : ℕ) where
  complete : Matching I G → Equiv.Perm G
  ext : ∀ M, M.Valid x → Extends M x (complete M)
  propose : ∀ M, G → Experiment M x X Q j → G → Offer I G
  selected : ∀ M, M.Valid x → ∀ h z, 0 < (surviving (complete M) (values x X) h z).card →
    ∃ owner, Selection M x X Q j (complete M) h z (propose M h z) owner

theorem policy_exists [Nonempty I] (x : I → G) (X : Finset I) (Q j : ℕ) :
    Nonempty (Policy x X Q j) := by
  obtain ⟨complete,ext⟩ := completion_exists x
  have line (M : Matching I G) (h : G) (z : Experiment M x X Q j) :
      ∃ p, M.Valid x → 0 < (surviving (complete M) (values x X) h z).card →
        ∃ owner, Selection M x X Q j (complete M) h z p owner := by
    let dummy : G → Offer I G := fun _ => ⟨0,[],0,Classical.arbitrary I,id⟩
    by_cases valid : M.Valid x
    · by_cases ep : 0 < (surviving (complete M) (values x X) h z).card
      · obtain ⟨p,owner,a⟩ := select (ext M valid) ep
        exact ⟨p,fun _ _ => ⟨owner,a⟩⟩
      exact ⟨dummy,fun _ hp => (ep hp).elim⟩
    exact ⟨dummy,fun ok => (valid ok).elim⟩
  choose p proof using line
  exact ⟨complete,ext,p,fun M ok h z => proof M h z ok⟩

def Policy.rate (a : Policy x X Q j) (C d r : ℕ) (M : Matching I G) :=
  avg (fun h => avg (fun z : Experiment M x X Q j =>
    score M x X Q j C d r (a.complete M) h z (a.propose M h z)))

theorem Policy.rate_nn (a : Policy x X Q j) (C d r : ℕ) (M : Matching I G) :
    0 ≤ a.rate C d r M :=
  div_nonneg (sum_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun _ _ => score_nn _ _ _ _ _ _ _ _ _ _ _ _) (by positivity)) (by positivity)

theorem Policy.candidates (a : Policy x X Q j) (ok : M.Valid x) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) (qp : 0 < Q) {h : G} {z : Experiment M x X Q j}
    (ready : Ready (a.complete M) (values x X) h z C d) :
    Candidates M x X Q j C d (a.complete M) h z (a.propose M h z) := by
  let E := surviving (a.complete M) (values x X) h z
  have size : M.holes.card*Q ≤ 32*C*E.card := by
    rw [← ok.card_vacant]
    exact_mod_cast ready.2
  have ep : 0 < E.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos mp qp) size)
  obtain ⟨owner,sel⟩ := a.selected M ok h z ep
  exact ⟨⟨owner,sel⟩,sel.pool dis ready.1,ep,size⟩

end ModularGame.Samples
