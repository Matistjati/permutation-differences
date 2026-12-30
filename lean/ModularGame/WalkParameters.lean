import ModularGame.WalkScale

/-!
# Explicit conditions and gain for the short-walk batch
-/
open Finset
noncomputable section
namespace ModularGame.Samples.Scale

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {x : I → G} {X : Finset I} {m n w Q A K g L limit a : ℕ}
  {D : Finset (AddChar G ℂ)}

theorem Range.spread_conditions (c : Range (Fintype.card G) m X.card w A Q)
    (few : Smooth.Spread (law (values x X)) D (time w)) (size : Q*D.card ≤ K*Fintype.card G) :
    Conditions x X m w Q (time w) (moment K w) (load A w Q) (ratio A w) := by
  have wp := c.wp
  refine ⟨c.big,c.lo,c.room,c.qp,?_,?_,c.budget,?_,⟨D,few,c.energy size⟩,c.losses,c.loads⟩
  · unfold ratio
    positivity
  · unfold moment
    positivity
  exact c.big.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show w ≤ time w by unfold time; omega))

theorem Range.conditions (c : Range (Fintype.card G) m X.card w A Q)
    (few : Smooth.Exceptions (law (values x X)) D) (size : Q*D.card ≤ K*Fintype.card G) :
    Conditions x X m w Q (time w) (moment K w) (load A w Q) (ratio A w) := by
  have : Nonempty ↥X := by simpa [nonempty_coe_sort,Finset.Nonempty] using card_pos.mp c.nonempty
  apply c.spread_conditions _ size
  exact few.spread (law_kernel _) (c.big.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show w ≤ time w by unfold time; omega)))

def denominator (A K w L : ℕ) := 32768 * moment K w * (1+8*ratio A w) * L

theorem gain (np : 0 < n) (wp : 0 < w) (cover : n ≤ m*Q*L)
    (amount : sufficient n m Q (moment K w) (ratio A w) limit g) :
    min (L*limit) m ≤ denominator A K w L * g := by
  unfold denominator
  rcases amount with enough | enough
  · have one : 0 < moment K w := by unfold moment; positivity
    have low : 2 ≤ 32768*moment K w*(1+8*ratio A w) := by
      exact (show 2 ≤ 32768*moment K w by omega).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    apply (min_le_left _ _).trans
    linarith only [Nat.mul_le_mul_left L enough,Nat.mul_le_mul_right (L*g) low]
  apply (min_le_right _ _).trans
  apply Nat.le_of_mul_le_mul_left _ np
  linarith only [Nat.mul_le_mul_right m cover,Nat.mul_le_mul_right L enough]

theorem denominator_bound (wp : 0 < w) :
    denominator A K w L ≤ 2^51 * (A+1) * (K+1) * w^3 * L := by
  have le : 0 < (A+1)*w^2 := by positivity
  have high : 1+8*ratio A w ≤ 2^22*(A+1)*w^2 := by
    unfold ratio
    linarith only [le]
  unfold denominator moment
  linarith only [Nat.mul_le_mul_right (32768*16384*(K+1)*w*L) high]

theorem Range.samples (c : Range n m a w A Q) : m*Q*(time w+1) ≤ 17*n*w :=
  (Nat.mul_le_mul c.cap c.steps).trans_eq (by ring)

end ModularGame.Samples.Scale
