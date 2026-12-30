import ModularGame.Support.Joint
import ModularGame.Hierarchy.Degree

/-!
# One complete trial for a dense support

Take Q = floor(n/m), which is at most the support size as soon
as m S ≥ n. This gives a multiplicative gain even if we refresh
the reference sample before every trial.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support
open Samples Scale

variable {n m S w g : ℕ}

structure Dense (n m S w : ℕ) : Prop where
  big : n < 2^w
  lo : 16 ≤ w
  pop : S ≤ n
  many : 16*m ≤ S
  wide : n ≤ m*S
  large : 131072*w^2 ≤ m
  vacancy : 512*w*m ≤ n

theorem Dense.long (b : Dense n m S w) : 32768*w ≤ m/4 := by
  have high := b.large
  have sq : w ≤ w^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by have := b.lo; omega)
  omega

theorem Dense.mp (b : Dense n m S w) : 16 ≤ m := by
  have := b.long
  have := b.lo
  omega

theorem Dense.mn (b : Dense n m S w) : m ≤ n := by
  have := b.pop
  have := b.many
  omega

theorem Dense.size (b : Dense n m S w) : n/m ≤ S := by
  apply Nat.le_of_mul_le_mul_left _ (by have := b.mp; omega : 0 < m)
  exact (Nat.mul_div_le n m).trans b.wide

theorem Dense.range (b : Dense n m S w) : Range n m (m/4) w 5 (n/m) := by
  have high := b.long
  have lo := b.lo
  have mn := b.mn
  refine ⟨b.big,b.lo,Nat.div_pos b.mn (by omega),by decide,?_,Nat.mul_div_le _ _,
    by omega,by omega,?_,b.vacancy⟩
  · unfold time
    omega
  rw [mul_pow]
  have := b.large
  omega

theorem Dense.gain (b : Dense n m S w)
    (amount : sufficient n m (n/m) (moment 256 w) (ratio 5 w) (m-1) g) :
    m ≤ 2^63 * w^3 * g := by
  have cover : n ≤ m*(n/m)*2 := by
    have le := Nat.mod_lt n b.range.mp
    have eq := Nat.mod_add_div n m
    have low : m ≤ m*(n/m) := Nat.le_mul_of_pos_right _ b.range.qp
    omega
  have le := Scale.gain b.range.np b.range.wp cover amount
  rw [min_eq_right (by have := b.mp; omega)] at le
  apply (le.trans (Nat.mul_le_mul_right _ (denominator_bound b.range.wp))).trans
  linarith only [Nat.zero_le (w^3*g)]

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}

def support (x : I → G) := (univ.image x).card

theorem dense_trial (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (b : Dense (Fintype.card G) M.holes.card (support x) w)
    (policy : ∀ T, Policy x T (Fintype.card G/M.holes.card) (time w)) :
    ∃ Z : Finset I, ∃ eval c, Z.image x = univ.image x ∧ Set.InjOn x ↑Z ∧
      Acquisition x Z M.holes.card M (M.holes.card/4) eval c ∧
      let Q := Fintype.card G/M.holes.card
      let p := eval (result x w 5 Q 1 policy)
      let price := c + eval (work x w Q)
      1/8 ≤ p ∧ p ≤ 1 ∧ Tendsto (restart p p) atTop (nhds 1) ∧
        Tendsto (restart p price) atTop (nhds (price/p)) ∧
        price/p * support x ≤ 304*(Fintype.card G:ℝ)^2*w := by
  obtain ⟨Z,eq,inj,card⟩ := representatives x
  change Z.card = support x at card
  obtain ⟨eval,c,a⟩ := acquire ok size (Z:=Z) (by rw [card]; exact b.many)
    (Nat.div_le_self _ 4) b.big b.lo b.long
  have big := b.mp
  have pop : 0 < Z.card := by rw [card]; have := b.many; omega
  have many : Fintype.card G/M.holes.card * 1 ≤ 1*Z.card := by
    rw [mul_one,one_mul,card]
    exact b.size
  exact ⟨Z,eval,c,eq,inj,a,by
    simpa only [card] using a.retry size b.range (Hierarchy.injective_iff.mp inj) many pop policy⟩

end ModularGame.Support
