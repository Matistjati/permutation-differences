import ModularGame.Template.Trial

/-!
# Finite scales for template correction

Here D is an integer within a factor two of n / L^4.  Z allows
the polylogarithmic slack in the excess per value.  The last two
inequalities leave room for the uniform mixing estimate and for
the trades that build the pool of first labels.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy Few

structure Scales (n : ℕ) where
  L : ℕ
  D : ℕ
  M : ℕ
  F : ℕ
  w : ℕ
  Z : ℕ
  wp : 16 ≤ w
  big : n < 2^w
  lp : 64 ≤ L
  zp : 0 < Z
  dp : 0 < D
  lo : D*L^4 ≤ 2*n
  hi : n ≤ 2*D*L^4
  bottom : L^2 ≤ F
  top : F ≤ M
  bound : M ≤ 2*D*L^2
  small : 2*(D+1) ≤ L/4
  mixRoom : (L/4)*((2+2*w)*L)^2 ≤ n
  tradeRoom : 8*((2+2*w)*L + 2*L*D*Z + (L+L/4+1)*M) ≤ n

namespace Scales
variable {n : ℕ} (C : Scales n)

def p := C.L/4
def W := 8192*C.w^2
def A := 8*C.Z
def maxHoles := (2+2*C.w)*C.L
def maxError := 2*C.L*C.D*C.Z
def cap := 2*C.D*C.Z
def debt := loss C.W C.A C.w
def reserve := C.debt + 2*C.Z + 1
def charge := 128*C.w*C.L*C.reserve

theorem positive : 0 < C.L := by have := C.lp; omega
theorem logPos : 0 < C.w := by have := C.wp; omega
theorem poolPos : 0 < C.p := by unfold p; have := C.lp; omega
theorem pool_le : C.p ≤ C.L := Nat.div_le_self _ _
theorem debtPos : 0 < C.debt := by
  have := C.logPos
  have := C.zp
  unfold debt loss W A
  positivity
theorem log : C.D < 2^C.w := by
  have l : 1 ≤ C.L := C.positive
  have le : C.D ≤ n := by
    have := C.tradeRoom
    have low : C.D ≤ 2*C.L*C.D*C.Z :=
      le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2*C.L by omega))
        (Nat.le_mul_of_pos_right _ C.zp)
    omega
  exact le.trans_lt C.big

theorem maxHoles_le : C.maxHoles ≤ n := by unfold maxHoles; have := C.tradeRoom; omega
theorem L_le : C.L ≤ C.maxHoles := Nat.le_mul_of_pos_left _ (by omega)

theorem width : (2+2*C.w)*8 ≤ C.W := by
  unfold W
  have := C.wp
  nlinarith
theorem widthPos : 0 < C.W := by have := C.width; omega

theorem upperRatio : C.maxHoles ≤ C.W*C.p := by
  have le : C.L ≤ 8*C.p := by unfold p; have := C.lp; omega
  calc
    _ ≤ (2+2*C.w)*(8*C.p) := Nat.mul_le_mul_left _ le
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ C.width
end Scales

variable {G : Type*} [Fintype G]

structure Problem (G : Type*) [Fintype G] extends Scales (Fintype.card G) where
  g : G → ℕ
  Y : Finset G
  total : ∑ d, g d = Fintype.card G
  light : Fintype.card G ≤ 4*∑ d, if g d ≤ M then g d else 0
  sparse : 64*Y.card ≤ L
  frequent : ∀ d ∈ Y, F ≤ g d

variable [DecidableEq G] [AddCommGroup G] {P : Problem G} {M N : State G} {u : ℕ}

def quota (P : Problem G) (M : State G) := M.error P.g ⌈/⌉ P.L
def due (P : Problem G) (M : State G) := if P.L < M.error P.g then M.error P.g else 0

structure Within (P : Problem G) (M : State G) : Prop where
  low : P.L ≤ M.holes
  budget : (M.holes:ℝ) + credit P.L (M.error P.g) ≤ P.maxHoles
  outside : ∀ d ∉ P.Y, M.gap P.g d = 0
  limit : ∀ d, M.gap P.g d * P.L^2 ≤ P.F*P.Z

namespace Within

theorem start (low : P.L ≤ M.holes) (high : M.holes ≤ 2*P.L)
    (out : ∀ d ∉ P.Y, M.gap P.g d = 0)
    (lim : ∀ d, M.gap P.g d * P.L^2 ≤ P.F*P.Z) : Within P M := by
  refine ⟨low,?_,out,lim⟩
  have fee := credit_bound P.logPos ((M.error_bound P.g).trans P.big.le) P.L
  have bound : (M.holes:ℝ) ≤ 2*P.L := by exact_mod_cast high
  unfold Scales.maxHoles
  push_cast
  linarith

theorem high (b : Within P M) : M.holes ≤ P.maxHoles := by
  have pos : 0 ≤ credit P.L (M.error P.g) := sum_nonneg fun _ _ => by positivity
  exact_mod_cast (le_add_of_nonneg_right pos).trans b.budget

theorem retain (b : Within P M) (holes : N.holes = M.holes)
    (same : ∀ d, N.gap P.g d = M.gap P.g d) : Within P N := by
  have err : N.error P.g = M.error P.g := sum_congr rfl fun d _ => same d
  exact ⟨holes.symm ▸ b.low, by rw [holes,err]; exact b.budget,
    fun d hd => (same d).trans (b.outside d hd),fun d => by rw [same]; exact b.limit d⟩

theorem after (b : Within P M) (alive : P.L < M.error P.g)
    (op : Improves M N P.g (quota P M) u) : Within P N := by
  have mono := op.holes
  have base := op.progress
  have size : M.holes + (M.S.card-N.S.card) = N.holes := by
    unfold State.holes
    have := card_le_univ M.S
    omega
  have paid : (M.S.card-N.S.card)*M.error P.g ≤ P.L*(M.error P.g - N.error P.g) := by
    rcases lt_or_eq_of_le mono with lt|eq
    · obtain ⟨le,drop⟩ := op.charge lt
      rw [show M.S.card-N.S.card=1 by omega,one_mul,mul_comm]
      exact (ceil_lower P.positive _).trans (Nat.mul_le_mul_right _ (by unfold quota at drop; omega))
    simp [eq]
  have work := pay (show 0 < M.error P.g by omega)
    (by omega : N.error P.g+(M.error P.g-N.error P.g)=M.error P.g) paid
  refine ⟨b.low.trans (by omega),le_trans ?_ b.budget,
    fun d hd => Nat.eq_zero_of_le_zero ((op.mono d).trans (b.outside d hd).le),
    fun d => (Nat.mul_le_mul_right _ (op.mono d)).trans (b.limit d)⟩
  rw [← size,Nat.cast_add,add_assoc]
  exact add_le_add le_rfl work

theorem total (b : Within P M) :
    M.error P.g = ∑ d ∈ P.Y, M.gap P.g d := by
  exact (sum_subset (subset_univ P.Y) fun d _ hd => b.outside d hd).symm

theorem err (b : Within P M) : M.error P.g ≤ P.maxError := by
  have single (d : G) : M.gap P.g d ≤ P.cap := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos P.positive 2)
    calc
      _ ≤ P.F*P.Z := b.limit d
      _ ≤ (2*P.D*P.L^2)*P.Z := Nat.mul_le_mul_right _ (P.top.trans P.bound)
      _ = _ := by unfold Scales.cap; ring
  rw [b.total]
  apply le_trans (sum_le_sum (s:=P.Y) fun d _ => single d)
  rw [sum_const,smul_eq_mul]
  have le : P.Y.card ≤ P.L := by have := P.sparse; omega
  exact (Nat.mul_le_mul_right _ le).trans (by unfold Scales.cap Scales.maxError; exact le_of_eq (by ring))

theorem quota_le (b : Within P M) : quota P M ≤ P.cap := by
  rw [quota,ceilDiv_le_iff_le_mul P.positive]
  exact b.err.trans (by unfold Scales.cap Scales.maxError; exact le_of_eq (by ring))

end Within

theorem quota_bounds (alive : P.L < M.error P.g) :
    0 < quota P M ∧ M.error P.g ≤ quota P M * P.L ∧
    quota P M * P.L ≤ 2*M.error P.g ∧ quota P M * P.D ≤ M.error P.g := by
  have a := ceil_lower P.positive (M.error P.g)
  have c := ceil_upper (M.error P.g) P.L
  have d : 2*P.D ≤ P.L := by have := P.small; omega
  have q : 0 < quota P M := Nat.pos_of_mul_pos_right ((by omega : 0 < M.error P.g).trans_le a)
  refine ⟨q,a,by unfold quota; omega,?_⟩
  have := Nat.mul_le_mul_left (quota P M) d
  unfold quota at *
  rw [mul_left_comm] at this
  omega

end ModularGame.Template
