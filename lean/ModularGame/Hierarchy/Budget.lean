import ModularGame.Hierarchy.Trace

/-!
# Initial state and total budget
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy
open Few

def budget (n L h : ℕ) := 1024*n*L*(h+2)^6

theorem reserve_bound {L : ℕ} (lp : 0 < L) (n h : ℕ) :
    reserve n L h ≤ 775*n*L*(h+2)^5 := by
  let v := n*L*(h+2)^4
  have large : n*L ≤ v := Nat.le_mul_of_pos_right _ (by positivity)
  have size : n ≤ v := (Nat.le_mul_of_pos_right _ lp).trans large
  have unit : rate n L h = 384*v := by unfold rate v; ring
  calc
    reserve n L h ≤ 775*v*h := by
      unfold reserve
      rw [unit]
      linarith only [Nat.mul_le_mul_right h large,Nat.mul_le_mul_right h size]
    _ ≤ 775*v*(h+2) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ = _ := by unfold v; ring

theorem budget_bound {L : ℕ} (lp : 0 < L) (n h : ℕ) :
    reserve n L h * (h+1) + n*(2*L+1) ≤ budget n L h := by
  have head : reserve n L h * (h+1) ≤ 775*n*L*(h+2)^6 := by
    apply (Nat.mul_le_mul (reserve_bound lp n h) (by omega : h+1 ≤ h+2)).trans
    exact le_of_eq (by ring)
  have tail : n*(2*L+1) ≤ 3*n*L*(h+2)^6 := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    linarith only [Nat.mul_le_mul_left n (by omega : 2*L+1 ≤ 3*L)]
  unfold budget
  linarith [Nat.zero_le (n*L*(h+2)^6)]

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {M : State G} {L h : ℕ} {P : Profile G L} {d : G}

def start (d : G) : State G := ⟨univ,Equiv.addRight d⟩

theorem initial (inside : d ∈ P.Y) : Limit P (Fintype.card G) (start d) := by
  intro z
  by_cases eq : z=d
  · exact Or.inr ⟨rfl,eq.symm ▸ inside⟩
  left
  have no : (start d).count z = 0 := by
    unfold State.count freq
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro v _ hit
    exact eq (by simpa [State.label,start] using hit.symm)
  rw [no]
  exact Nat.zero_le _

omit [DecidableEq G] in
theorem Profile.member (P : Profile G L) : P.Y.Nonempty := by
  by_contra h
  have hp := P.hp
  simp [Profile.h,not_nonempty_iff_eq_empty.mp h] at hp

theorem initial_bound (P : Profile G L) (d : G) (hp : 0 < h) (big : Fintype.card G < 2^h) :
    (↑(Fintype.card G*h:ℕ):ℝ) +
      value (start d) (P.allow (Fintype.card G)) L (Fintype.card G) h ≤
      budget (Fintype.card G) L h := by
  let n := Fintype.card G
  let g := P.allow n
  have small := ((start d).error_bound g).trans big.le
  have work := credit_bound hp small (rate n L h)
  have holes := mul_le_mul_of_nonneg_left (credit_bound hp small (3*L))
    (Nat.cast_nonneg (α:=ℝ) n)
  have height : Nat.clog 2 n ≤ h := Nat.clog_le_of_le_pow big.le
  have rest := (Nat.cast_le (α:=ℝ)).mpr (Nat.mul_le_mul_left (reserve n L h) height)
  have cap := (Nat.cast_le (α:=ℝ)).mpr (budget_bound P.lp n h)
  apply le_trans _ cap
  change (↑(n*h:ℕ):ℝ) + (credit (rate n L h) ((start d).error g) +
    (n:ℝ)*(credit (3*L) ((start d).error g) + ((start d).holes+2*L+1:ℕ)) +
    (reserve n L h : ℝ)*Nat.clog 2 n) ≤ _
  rw [show (start d).holes=0 by simp [State.holes,start]]
  unfold reserve at *
  push_cast at *
  linarith only [work,holes,rest]

end ModularGame.Hierarchy
