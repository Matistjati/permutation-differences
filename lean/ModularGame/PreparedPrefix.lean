import ModularGame.LongList

/-!
# Realizing the prefix outside the supplied reserve

The initial hole count u is large enough for both inequalities of
the prefix construction for every support size.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Retire

variable {n B L u w : ℕ}

theorem Stage.order_le (s : Stage n L u u) : u ≤ n := by
  have large := s.large
  have le := Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left (by omega : 4 ≤ L) 2)
  linarith [s.upper,s.root]

theorem Stage.base (s : Stage n L u u) (S : ℕ) : Block.Base n L u S 1 := by
  have large := s.large
  have active := s.active
  refine ⟨s.lp,by decide,by omega,s.lower.trans ?_,s.lower.trans ?_⟩
  · linarith [Nat.mul_le_mul_right (u*L) s.ml]
  · rw [one_mul]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {D F : Finset G} {A E : Finset I}

theorem fast_prefix (size : Fintype.card I = Fintype.card G)
    (start : Stage (Fintype.card G) L u u) (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (count : A.card = B+u) (x : I → G) (p : Fin B → G) :
    ∃ M z, Prefix x p A M ∧ Block.Realized (augmented x p) (original B A)ᶜ L 1 w M z ∧
      z ≤ Block.totalCost (Fintype.card G) L 1 w := by
  have eq : (original B A)ᶜ.card + u = Fintype.card G := by
    rw [prefix_size size count, Nat.sub_add_cancel start.order_le]
  obtain ⟨M,z,run,ok,used,le⟩ := Block.realize (x:=augmented x p) eq (start.base _) big wl
  exact ⟨M,z,⟨ok,used⟩,run,le⟩

def SuppliedSolution (x : I → G) (L u w : ℕ) :=
  ∃ (A E : Finset I) (F : Finset G) (B : ℕ) (p : Fin B → G),
    A.card = B+u ∧ A.card ≤ reserveCap u w ∧ Stock x A E F L u w ∧
    Padded x univ (univ.image x) p (Fintype.card G) u ∧
    ∃ M i a b k z t c, Block.Realized (augmented x p) (original B A)ᶜ L 1 w M i ∧
      i ≤ Block.totalCost (Fintype.card G) L 1 w ∧ Construction x p A F L u w M a b k z t c ∧
      (∀ j, x j = a j + b j) ∧ Charges (Fintype.card G) B L u w k z t c

theorem supplied_solution (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (start : Stage (Fintype.card G) L u u)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (few : (univ.image x).card ≤ u)
    (supply : Supplied x univ L u w) : SuppliedSolution x L u w := by
  obtain ⟨A,_,lo,hi,E,F,stock⟩ := supply
  let B := A.card-u
  have count : A.card = B+u := (Nat.sub_add_cancel lo).symm
  obtain ⟨p,pad⟩ := padded_full x size few B
  obtain ⟨M,i,pref,run,le⟩ := fast_prefix size start big wl count x p
  obtain ⟨a,b,k,z,t,c,final⟩ := after_prefix size zero start big wl stock count pad pref
  exact ⟨A,E,F,B,p,count,hi,stock,pad,M,i,a,b,k,z,t,c,run,le,final⟩

end ModularGame.Few
