import ModularGame.Retirement

/-!
# Composition of the nonconcentrated construction

Find the reserve, distribute the extra labels, take any valid prefix
outside the reserve, run the supplied batches and retire all extras.
The prefix can be obtained from the elementary existence theorem.
Its fast implementation is a separate question.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Retire

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {D F : Finset G} {A E : Finset I}
  {B L u w : ℕ} {p : Fin B → G} {M : Matching (I ⊕ Fin B) G}

def Construction (x : I → G) (p : Fin B → G) (A : Finset I) (F : Finset G)
    (L u w : ℕ) (M : Matching (I ⊕ Fin B) G) (a b : I ≃ G) (k z t c : ℕ) :=
  Prefix x p A M ∧ ∃ N Z,
    Rounds (augmented x p) F L u w M (original B A) N Z k z ∧ N.Valid (augmented x p) ∧
    L ≤ N.holes.card ∧ N.holes.card ≤ 2*L ∧ A.card ≤ Z.card + budget u w ∧
    Finish x p N a b t c

def Charges (n B L u w k z t c : ℕ) :=
  k ≤ 2*(factor w*L)*w ∧ z ≤ k*(64*n*w) ∧ t*L ≤ 2*(n*(3*B+2*u))*w ∧ c ≤ 2*L*n

theorem after_prefix (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (start : Stage (Fintype.card G) L u u)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (stock : Stock x A E F L u w) (count : A.card = B+u)
    (pad : Padded x univ D p (Fintype.card G) u) (pref : Prefix x p A M) :
    ∃ a b k z t c, Construction x p A F L u w M a b k z t c ∧
      (∀ i, x i = a i + b i) ∧ Charges (Fintype.card G) B L u w k z t c := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  obtain ⟨eq,dis⟩ := pref.start size count
  obtain ⟨N,Z,k,z,run,ok,lo,hi,_,_,spent,steps,work⟩ :=
    (lift_stock stock p).run start big wl pref.1 dis eq
  obtain ⟨a,b,t,c,final,sol,exchange,last⟩ :=
    finish size zero big (by omega) start.lp pad ok lo hi
  rw [original_count] at spent
  exact ⟨a,b,k,z,t,c,⟨pref,N,Z,run,ok,lo,hi,spent,final⟩,sol,steps,work,exchange,last⟩

/-- Either a direct concentration case occurs, or there is a complete
construction via prescribed multiplicities and a supplied reserve.
The four charges count batches, preparation lookups, correction work,
and final single-insertion lookups. -/
theorem construction (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (start : Stage (Fintype.card G) L u u)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (few : (univ.image x).card ≤ u) :
    Concentrated x univ L u w ∨
    ∃ (A E : Finset I) (F : Finset G) (B : ℕ) (p : Fin B → G),
      A.card = B+u ∧ A.card ≤ reserveCap u w ∧ Stock x A E F L u w ∧
      Padded x univ (univ.image x) p (Fintype.card G) u ∧
      ∃ M a b k z t c, Construction x p A F L u w M a b k z t c ∧
        (∀ i, x i = a i + b i) ∧ Charges (Fintype.card G) B L u w k z t c := by
  have un : u ≤ Fintype.card G := by
    have le := start.upper
    have root := start.root
    have a := start.large
    have b := Nat.pow_le_pow_left (by omega : 4 ≤ L) 2
    have c := Nat.mul_le_mul_right (L^2) b
    linarith
  rcases initial_reserve x univ big (by omega) start.lp few (un.trans big.le) with
    concentrated | ⟨A,_,lo,hi,E,F,stock⟩
  · exact Or.inl concentrated
  let B := A.card-u
  have count : A.card = B+u := (Nat.sub_add_cancel lo).symm
  obtain ⟨p,pad⟩ := padded_full x size few B
  obtain ⟨M,pref⟩ := prefix_exists size count start.mp x p
  exact Or.inr ⟨A,E,F,B,p,count,hi,stock,pad,M,after_prefix size zero start big wl stock count pad pref⟩

end ModularGame.Few
