import ModularGame.Support.Main

/-!
# Adapting the packet count to the frequency cap

Use only the numerical assumptions needed for the acquisition law.
We may start as soon as the number of unassigned occurrences is
small relative to the reference list and the group order.
-/
open Finset
noncomputable section
namespace ModularGame.Partial
open Support Samples Scale

variable {n m S w F L R Q g : ℕ}

def packets (n m S F : ℕ) := min (n/m) (S/F)

def Individual (n m S w : ℕ) := Early n m S w ∨ m < fixed w

structure Setting (n S w F L R : ℕ) : Prop where
  big : n < 2^w
  lo : 16 ≤ w
  pop : S ≤ n
  fp : 0 < F
  fs : F ≤ S
  lp : 0 < L
  rp : 0 < R
  cap : n*F ≤ R*L*S

structure Window (n m S w F L R : ℕ) : Prop extends Setting n S w F L R where
  active : R < m
  large : fixed w ≤ m
  many : 16*m ≤ S
  vacancy : 512*w*m ≤ n

theorem floor_twice (le : F ≤ S) (fp : 0 < F) : S ≤ F * (S/F) * 2 := by
  have high := Nat.mod_lt S fp
  have low := Nat.le_mul_of_pos_right F (Nat.div_pos le fp)
  have := Nat.mod_add_div S F
  omega

theorem Setting.wp (a : Setting n S w F L R) : 0 < w := by have := a.lo; omega
theorem Setting.sp (a : Setting n S w F L R) : 0 < S := a.fp.trans_le a.fs

theorem Window.mp (a : Window n m S w F L R) : 0 < m := a.rp.trans a.active
theorem Window.mn (a : Window n m S w F L R) : m ≤ n := by
  have := a.pop
  have := a.many
  omega

theorem Window.long (a : Window n m S w F L R) : 32768*w ≤ m/4 := by
  have high : 131072*w^2 ≤ m := a.large
  have sq : w ≤ w^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ a.wp
  omega

theorem Window.cover (a : Window n m S w F L R) : n ≤ m * packets n m S F * (2*L) := by
  unfold packets
  rcases le_total (n/m) (S/F) with low|high
  · rw [min_eq_left low,← mul_assoc]
    exact (floor_twice a.mn a.mp).trans (Nat.le_mul_of_pos_right _ a.lp)
  rw [min_eq_right high]
  apply Nat.le_of_mul_le_mul_right _ a.fp
  have b := a.cap.trans (Nat.mul_le_mul_right S (Nat.mul_le_mul_right L a.active.le))
  exact (b.trans (Nat.mul_le_mul_left _ (floor_twice a.fs a.fp))).trans_eq (by ring)

theorem Window.packet_cap (_a : Window n m S w F L R) :
    packets n m S F * F ≤ 1*S := by
  rw [one_mul,mul_comm]
  exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)

theorem Window.range (a : Window n m S w F L R) :
    Range n m (m/4) w 5 (packets n m S F) := by
  have high := a.long
  have lo := a.lo
  have mn := a.mn
  have qp : 0 < packets n m S F := lt_min (Nat.div_pos a.mn a.mp) (Nat.div_pos a.fs a.fp)
  have cap : m * packets n m S F ≤ n :=
    (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  refine ⟨a.big,a.lo,qp,by decide,?_,cap,by omega,by omega,?_,a.vacancy⟩
  · unfold time
    omega
  rw [mul_pow]
  have : 131072*w^2 ≤ m := a.large
  omega

theorem Window.gain (a : Window n m S w F L R)
    (amount : sufficient n m (packets n m S F) (moment 256 w) (ratio 5 w) (m-R) g) :
    m-R ≤ Support.factor w * L * g := by
  have low : m-R ≤ min (2*L*(m-R)) m :=
    le_min (Nat.le_mul_of_pos_left _ (by have := a.lp; omega)) (Nat.sub_le _ _)
  have le := low.trans (Scale.gain a.range.np a.wp a.cover amount)
  apply (le.trans (Nat.mul_le_mul_right _ (denominator_bound a.wp))).trans
  unfold Support.factor
  linarith only [Nat.zero_le (w^3*L*g)]

end ModularGame.Partial
