import ModularGame.Reserve.Depth

/-!
# A uniform fifth-root algorithm and the input-dependent minimum

The cost is an upper bound on the expected charge of the specified
algorithm, with the charge and success limits taken at a common cutoff.
At a subgroup node we use an envelope valid for every distribution
of the returned permutations. No logarithmic factors or group model
costs are inferred here from an asymptotic RAM assumption.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Adaptive

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w Λ : ℕ}

def Fifth (x : I → G) (w Λ : ℕ) : Algorithm I G := fun a b c cost done =>
  ∃ (_ : Nonempty I), Layer (program w Λ (w-1)) x (rounded (Fintype.card G)) w Λ
    ⟨c,1,cost,done⟩ a b

def scaleLog (n : ℕ) := max 1024 (Nat.log 2 n + 1)

theorem log_large (n : ℕ) : 1024 ≤ scaleLog n := le_max_left _ _

theorem log_big (n : ℕ) : n < 2^scaleLog n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem fifth_run (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (wp : 1024 ≤ w) (big : Fintype.card G < 2^w) (base : w^200 ≤ Λ) :
    Result x (Fifth x w Λ) (Fintype.card G * (rounded (Fintype.card G):ℝ) *
      (w*(Λ:ℝ)^26)) := by
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  obtain ⟨⟨c,p,cost,done⟩,a,b,run,lim,one,pay⟩ := at_root size zero wp big base
  change p = 1 at one
  subst p
  refine ⟨a,b,c,cost,done,⟨ne,run⟩,run.sum,lim.1,lim.2,pay.trans_eq ?_⟩
  unfold levels perItem
  ring

theorem upper_log (wp : 1024 ≤ w) :
    max ((w:ℝ)*(↑(w^200:ℕ):ℝ)^26) (overhead w) ≤ (w:ℝ)^5201 := by
  apply max_le
  · rw [Nat.cast_pow,← pow_mul,← pow_succ']
  have pos : 0 < (w:ℝ) := by exact_mod_cast (by omega : 0 < w)
  have low : (1024:ℝ) ≤ w := by exact_mod_cast wp
  have two : ((w:ℝ)+2)^6 ≤ 2^6*(w:ℝ)^6 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have factor : (2:ℝ)^74*2^6 ≤ (w:ℝ)^8 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) low 8
    norm_num at this ⊢
    exact this
  unfold overhead
  apply (mul_le_mul_of_nonneg_left two (by positivity : (0:ℝ) ≤ 2^74)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right factor (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by decide)

end ModularGame.Reserve

namespace ModularGame
open Adaptive Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G}

theorem fifth_abelian (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Result x (Fifth x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) := by
  let n := Fintype.card G
  let w := scaleLog n
  have pow : (n:ℝ)^(6/5:ℝ) = n*fifth n := by
    have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [show (6/5:ℝ) = 1+1/5 by norm_num,Real.rpow_add pos,Real.rpow_one]
    rfl
  apply (fifth_run size zero (log_large n) (log_big n) (le_refl _)).mono
  have factor := (le_max_left _ _).trans (upper_log (log_large n))
  have hi := fifth_upper (rounded_hi n Fintype.card_pos)
  rw [pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) factor
    (by positivity) (by unfold fifth; positivity)).trans_eq (by ring)

theorem adaptive_abelian (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Result x (select x w (rounded n) (Fifth x w (w^200)))
      (2*n*paperRate x*(w:ℝ)^5201) := by
  let n := Fintype.card G
  have wp := log_large n
  have a := fifth_run size zero wp (log_big n) (le_refl _)
  apply (Adaptive.adaptive size zero (log_big n) (by omega)
    (rounded_hi n Fintype.card_pos) a).mono
  apply mul_le_mul_of_nonneg_left (upper_log wp)
  unfold paperRate fifth
  positivity

theorem fifth_cyclic {n : ℕ} [NeZero n] {x : Fin n → ZMod n} (zero : ∑ i, x i = 0) :
    let w := scaleLog n
    Result x (Fifth x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) := by
  simpa only [ZMod.card] using fifth_abelian (by rw [Fintype.card_fin,ZMod.card]) zero

theorem adaptive_cyclic {n : ℕ} [NeZero n] {x : Fin n → ZMod n} (zero : ∑ i, x i = 0) :
    let w := scaleLog n
    Result x (select x w (rounded n) (Fifth x w (w^200))) (2*n*paperRate x*(w:ℝ)^5201) := by
  simpa only [ZMod.card] using adaptive_abelian (by rw [Fintype.card_fin,ZMod.card]) zero

end ModularGame
