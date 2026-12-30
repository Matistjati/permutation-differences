import ModularGame.Reserve.Any

/-!
# Uniform expected charge for the selected algorithm

The quantifier in `Sound` ranges over process certificates. For
each such certificate, both limits and the bound hold. Existence for
zero-sum inputs is supplied separately by `fifth_abelian` and
`adaptive_abelian`.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Adaptive
open Support Reserve

variable {I G : Type*} [Fintype I] [DecidableEq G] [Fintype G] [AddCommGroup G]
  {x : I → G} {w Λ T : ℕ} {P : Algorithm I G} {K : ℝ}

def Sound (x : I → G) (P : Algorithm I G) (b : ℝ) :=
  ∀ (a d : I ≃ G) (c : ℝ) (cost done : ℕ → ℝ),
    P a d c cost done → (∀ i, x i = a i + d i) ∧ Tendsto cost atTop (nhds c) ∧
      Tendsto done atTop (nhds 1) ∧ c ≤ b

omit [Fintype I] [DecidableEq G] [Fintype G] in
theorem Sound.mono {a b : ℝ} (h : Sound x P a) (le : a ≤ b) : Sound x P b := by
  intro p q c cost done r
  obtain ⟨w,t,u,low⟩ := h p q c cost done r
  exact ⟨w,t,u,low.trans le⟩

variable [DecidableEq I]

theorem fifth_sound (x : I → G)
    (wp : 1024 ≤ w) (big : Fintype.card G < 2^w) (base : w^200 ≤ Λ) :
    Sound x (Fifth x w Λ) (Fintype.card G * (rounded (Fintype.card G):ℝ) *
      (w*(Λ:ℝ)^26)) := by
  rintro a d c cost done ⟨ne,run⟩
  let _ : Nonempty I := ne
  obtain ⟨lim,one,pay,_⟩ := any_root run wp big base
  refine ⟨run.sum,lim.1,lim.2,pay.trans_eq ?_⟩
  unfold levels perItem
  ring

theorem frequent_sound (x : I → G) (big : Fintype.card G < 2^w) (wp : 0 < w) :
    Sound x (Frequent x w) (Fintype.card G*(J x:ℝ)*overhead w) := by
  intro a d c cost done run
  cases run with
  | run _ _ inside proc route =>
    have fee := (add_le_add le_rfl (proc.bound wp big le_rfl
      (Hierarchy.initial inside))).trans (Hierarchy.initial_bound _ _ wp big)
    refine ⟨route.result,proc.tends.1.const_add _,proc.tends.2,fee.trans ?_⟩
    unfold Hierarchy.budget overhead
    push_cast
    linarith only [show (0:ℝ) ≤ Fintype.card G*(J x:ℝ)*((w:ℝ)+2)^6 by positivity]

theorem dense_sound (x : I → G) (big : Fintype.card G < 2^w) (wp : 0 < w) :
    Sound x (Dense x w)
      (Fintype.card G*((Fintype.card G:ℝ)/Support.support x)*overhead w) := by
  rintro a d c cost done ⟨run,route⟩
  have size := Fintype.card_congr a
  have pos := Support.support_pos size x
  have eq : (Matching.empty I G).holes.card = Fintype.card G := by
    rw [Matching.empty_holes,card_univ]
  have mp : 0 < (Matching.empty I G).holes.card := by rw [eq]; exact Fintype.card_pos
  have charge := (le_div_iff₀ pos).mp (run.bound size wp (Matching.empty_valid x) mp)
  rw [eq] at charge
  refine ⟨route.result,(run.tends size).1,(run.tends size).2,?_⟩
  apply le_of_mul_le_mul_right _ pos
  apply (charge.trans (Support.setup wp big)).trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ pos.ne']
  unfold Support.budget overhead
  push_cast
  have low : (w:ℝ)^5 ≤ ((w:ℝ)+2)^6 := by
    exact (pow_le_pow_left₀ (by positivity) (show (w:ℝ) ≤ w+2 by norm_num) _).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) w]) (by decide))
  linarith only [mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ (Fintype.card G:ℝ)^2 by positivity)]

theorem select_sound (size : Fintype.card I = Fintype.card G)
    (big : Fintype.card G < 2^w) (wp : 0 < w)
    (base : Sound x P (Fintype.card G*(T:ℝ)*K)) :
    Sound x (select x w T P) (Fintype.card G*rate x T*max K (overhead w)) := by
  let n := Fintype.card G
  let r := (n:ℝ)/support x
  have pos := support_pos size x
  have rnn : 0 ≤ r := by unfold r; positivity
  have le (j : ℕ) : (j:ℝ) ≤ r ↔ j*support x ≤ n := by
    unfold r
    rw [le_div_iff₀ pos]
    exact_mod_cast Iff.rfl
  unfold select rate
  split
  next good =>
    have a : (T:ℝ) ≤ J x := Nat.cast_le.mpr good.1
    rw [min_eq_left (le_min a ((le T).mpr good.2))]
    exact base.mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  next other =>
    split
    next many =>
      have lt : J x ≤ T := le_of_not_ge (fun h => other ⟨h,(Nat.mul_le_mul_right _ h).trans many⟩)
      rw [min_eq_left ((le (J x)).mpr many),min_eq_right (Nat.cast_le.mpr lt)]
      exact (frequent_sound x big wp).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    next few =>
      have above : r ≤ J x := le_of_not_ge (fun h => few ((le _).mp h))
      have low : r ≤ T := le_of_not_ge (fun h => other
        ⟨Nat.cast_le.mp (h.trans above),(le _).mp h⟩)
      rw [min_eq_right above,min_eq_right low]
      exact (dense_sound x big wp).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end ModularGame.Adaptive

namespace ModularGame
open Adaptive Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G}

theorem fifth_all (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    Sound x (Fifth x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) := by
  let n := Fintype.card G
  let w := scaleLog n
  have pow : (n:ℝ)^(6/5:ℝ) = n*fifth n := by
    have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [show (6/5:ℝ) = 1+1/5 by norm_num,Real.rpow_add pos,Real.rpow_one]
    rfl
  apply (fifth_sound x (log_large n) (log_big n) (le_refl _)).mono
  have factor := (le_max_left _ _).trans (upper_log (log_large n))
  have hi := fifth_upper (rounded_hi n Fintype.card_pos)
  rw [pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) factor
    (by positivity) (by unfold fifth; positivity)).trans_eq (by ring)

theorem adaptive_all (size : Fintype.card I = Fintype.card G) (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    Sound x (select x w (rounded n) (Fifth x w (w^200)))
      (2*n*paperRate x*(w:ℝ)^5201) := by
  let n := Fintype.card G
  let w := scaleLog n
  have wp := log_large n
  have a := fifth_sound x wp (log_big n) (le_refl _)
  apply (select_sound size (log_big n) (by omega) a).mono
  have hi := rounded_hi n Fintype.card_pos
  have le : n*rate x (rounded n) ≤ 2*n*paperRate x := by
    linarith only [mul_le_mul_of_nonneg_left (rate_bound x hi) (Nat.cast_nonneg n)]
  exact mul_le_mul le (upper_log wp) (le_max_of_le_right (by unfold overhead; positivity))
    (by unfold paperRate fifth; positivity)

end ModularGame
