import ModularGame.Long.ShortRun
import ModularGame.Long.FlowRun
import ModularGame.Long.ListRun

/-!
# Charges for attempted batches

Every branch pays the preparation, all first packets, and three
complete passes for the two reflections. The additional allowance
covers scanning short continuations, plus a budget proportional to
the number of packets times their maximum continuation length for
routing. In particular no condition on the sampled pool's spectrum
enters these estimates.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Scale

variable {n m a z d w L Λ b : ℕ}

def allowance (n N b w : ℕ) := 2^16*(n+N*b)*(w+1)^2

theorem packet_slots (s : Setting n m a w 1 L) (size : b ≤ L) :
    m*Scale.quota n m L*b ≤ 2*n := by
  apply (Nat.mul_le_mul_left _ size).trans
  unfold Scale.quota
  linarith only [Few.ceil_upper n (m*L),s.total]

theorem allowance_bound (s : Setting n m a w 1 L) (slack : w^100 ≤ Λ) (size : b ≤ L) :
    36*n*w + allowance n (m*Scale.quota n m L) b w ≤ n*Λ := by
  have wp := s.range.wp
  have a : (w+1)^2 ≤ 4*w^2 := by
    have := Nat.pow_le_pow_left (show w+1 ≤ 2*w by omega) 2
    simpa [mul_pow] using this
  have big : 2^20*w^2 ≤ Λ := by
    have c := (by decide : 2^20 ≤ 16^5).trans (Nat.pow_le_pow_left s.lo 5)
    exact (Nat.mul_le_mul_right (w^2) c).trans
      (by rw [← pow_add]; exact (Nat.pow_le_pow_right wp (by decide : 5+2 ≤ 100)).trans slack)
  have f : n + m*Scale.quota n m L*b ≤ 3*n := by have := packet_slots s size; omega
  unfold allowance
  linarith only [Nat.mul_le_mul f a,Nat.mul_le_mul_left n big,
    Nat.mul_le_mul_left n (Nat.le_self_pow (by decide : 2 ≠ 0) w),Nat.zero_le (n*w)]

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {X Z : Finset I}

def trialCharge (x : I → G) (M : Matching I G) (w L b : ℕ) :=
  let Q := Short.Count M L
  Samples.charge x M Q (time w) w + (allowance (Fintype.card G) (M.holes.card*Q) b w : ℝ)

theorem trialCharge_nn (x : I → G) (M : Matching I G) (w L b : ℕ) :
    0 ≤ trialCharge x M w L b := by
  have nn (j : ℕ) (N : Matching I G) : 0 ≤ Mixing.cost x j N := by
    induction j generalizing N with
    | zero => simp [Mixing.cost]
    | succ j ih =>
      rw [Mixing.cost]
      exact div_nonneg (sum_nonneg (fun _ _ => add_nonneg (Nat.cast_nonneg _) (ih _)))
        (Nat.cast_nonneg _)
  unfold trialCharge Samples.charge
  exact add_nonneg (add_nonneg (add_nonneg (nn _ _) (Nat.cast_nonneg _))
    (by positivity)) (Nat.cast_nonneg _)

theorem trialCharge_le (ok : M.Valid x) (s : Short.Size M X w L) (slack : w^100 ≤ Λ)
    (size : b ≤ L) : trialCharge x M w L b ≤ Fintype.card G*(Λ:ℝ) := by
  have first := Samples.charge_bound ok s.range.mp s.range.wp s.range.samples
  refine (add_le_add_left first _).trans ?_
  exact_mod_cast allowance_bound s slack size

theorem longCharge_le (ok : M.Valid x) (u : Sizes M x X Z d w L Λ) :
    trialCharge x M w L (32*length (Fintype.card G) M.holes.card d L*w^10) ≤
      Fintype.card G*(Λ:ℝ) :=
  trialCharge_le ok u.setting u.slack (by have := u.marks; omega)

end ModularGame.Long
