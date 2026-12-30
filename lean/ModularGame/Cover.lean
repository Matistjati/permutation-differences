import ModularGame.Mixing

/-!
# Comparing randomized hole sets with independent uniform samples

The initial unrefreshed holes contribute an exponentially decaying
error. The remainder is bounded by the same increasing event on the
set of independent uniform samples. This avoids conditioning on all
slots having been replaced, which may bias the samples.
-/
open Finset
noncomputable section
namespace ModularGame.Mixing
open Matching

variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {M : Matching I G} {x : I → G} {p : G × G} {f : G → ℝ}
  {u : G → G → G} {T : Finset G}

def unseen (T : Finset G) (s : G) : ℝ := if s ∈ T then 0 else 1

omit [AddCommGroup G] in
theorem loss (pos : 0 < M.holes.card) (f : G → ℝ) :
    ∑ p ∈ events M, (score f M - f p.2) =
      (events M).card * (factor M.holes.card * score f M) := by
  have old : ∑ p ∈ events M, f p.2 = Fintype.card G * score f M := by
    rw [events,sum_product]
    simp only [score,sum_const,nsmul_eq_mul,card_univ]
  rw [sum_sub_distrib,old,sum_const,nsmul_eq_mul,event_card,Nat.cast_mul,factor]
  have hp : (M.holes.card:ℝ) ≠ 0 := by positivity
  field_simp

theorem unseen_step (ok : M.Valid x) (pair : M.Pairing x p.1 (u p.1))
    (hp : p ∈ events M) (T : Finset G) :
    score (unseen (insert (u p.1 p.2) T)) (swap M x p) ≤
      score (unseen T) M - unseen T p.2 := by
  let v := u p.1 p.2
  have hs := (mem_product.mp hp).2
  have eq : unseen (insert v T) v = 0 := by simp [unseen]
  rw [score_update ok pair hp,eq,add_zero]
  unfold score
  rw [← sum_erase_add M.holes (unseen (insert v T)) hs, ← sum_erase_add M.holes (unseen T) hs,
    add_sub_cancel_right,add_sub_cancel_right]
  apply sum_le_sum
  intro s _
  by_cases mem : s ∈ T
  · simp [unseen,mem]
  · simp [unseen,mem]; split <;> norm_num

def iid (pay : Finset G → ℝ) : ℕ → Finset G → ℝ
  | 0, T => pay T
  | j+1, T => (∑ v, iid pay j (insert v T)) / Fintype.card G

theorem factor_nonneg {m : ℕ} (pos : 0 < m) : 0 ≤ factor m :=
  sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast pos) (by positivity))

theorem dominate (ok : M.Valid x) (pos : 0 < M.holes.card)
    (pay : Matching I G → ℝ) (upper : Finset G → ℝ)
    (dom : ∀ N S, pay N ≤ score (unseen S) N + upper S) (j : ℕ) (T : Finset G) :
    forecast x pay j M ≤ factor M.holes.card ^ j * score (unseen T) M + iid upper j T := by
  induction j generalizing M T with
  | zero => simpa [forecast,iid] using dom M T
  | succ j ih =>
    choose v pair using (fun h => pairing_exists ok h)
    have term (p : G × G) (hp : p ∈ events M) :
        forecast x pay j (swap M x p) ≤
          factor M.holes.card ^ j * (score (unseen T) M - unseen T p.2) +
          iid upper j (insert (v p.1 p.2) T) := by
      have size := swap_size ok hp
      have child := ih (swap_valid ok hp) (by rwa [size]) (insert (v p.1 p.2) T)
      rw [size] at child
      apply child.trans
      exact add_le_add (mul_le_mul_of_nonneg_left (unseen_step ok (pair p.1) hp T)
        (pow_nonneg (factor_nonneg pos) _)) le_rfl
    rw [forecast,div_le_iff₀ (event_pos pos)]
    apply (sum_le_sum term).trans
    rw [sum_add_distrib, ← mul_sum, loss pos,
      marginal ok pair (fun w => iid upper j (insert w T)),event_card,Nat.cast_mul,iid,
      pow_succ (factor M.holes.card)]
    have pn : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact le_of_eq (by field_simp)

/-- Every increasing event of the final hole set is dominated by
the same event on j independent samples up to a coupon error. -/
theorem increasing (ok : M.Valid x) (pos : 0 < M.holes.card)
    (pay : Finset G → ℝ) (nn : ∀ S, 0 ≤ pay S) (le : ∀ S, pay S ≤ 1)
    (mono : Monotone pay) (j : ℕ) :
    forecast x (fun N => pay N.holes) j M ≤
      bias M.holes.card j + iid pay j ∅ := by
  have dom (N : Matching I G) (S : Finset G) :
      pay N.holes ≤ score (unseen S) N + pay S := by
    have nonneg (i : G) (_ : i ∈ N.holes) : 0 ≤ unseen S i := by
      unfold unseen; split <;> norm_num
    by_cases sub : N.holes ⊆ S
    · exact le_add_of_nonneg_of_le (sum_nonneg nonneg) (mono sub)
    · obtain ⟨i,hi,miss⟩ := not_subset.mp sub
      have one : 1 = unseen S i := by simp [unseen,miss]
      exact (le N.holes).trans (le_add_of_le_of_nonneg
        ((le_of_eq one).trans (single_le_sum nonneg hi)) (nn _))
  apply (dominate ok pos _ pay dom j ∅).trans
  exact add_le_add (bias_le pos (fun _ => by simp [unseen]) j) le_rfl

def excess (f : G → ℝ) (L : ℝ) (T : Finset G) : ℝ :=
  if L ≤ ∑ t ∈ T, f t then 1 else 0

def mean (f : G → ℝ) := (∑ t, f t) / (Fintype.card G:ℝ)

omit [DecidableEq G] in
theorem nonneg_exp (nn : ∀ t, 0 ≤ f t) (le : ∀ t, f t ≤ 1) :
    (∑ t, Real.exp (f t)) / Fintype.card G ≤ Real.exp (2*mean f) := by
  apply le_trans _ (Real.add_one_le_exp _)
  have np : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ np]
  apply (sum_le_sum (fun t _ => exp_linear (nn t) (le t))).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,mean]
  exact le_of_eq (by field_simp; ring)

theorem iid_excess (nn : ∀ t, 0 ≤ f t) (le : ∀ t, f t ≤ 1)
    (L : ℝ) (j : ℕ) (T : Finset G) :
    iid (excess f L) j T ≤ Real.exp ((∑ t ∈ T, f t) - L + j * (2 * mean f)) := by
  induction j generalizing T with
  | zero =>
    simp only [iid, excess, Nat.cast_zero,zero_mul,add_zero]
    split
    next hi => rw [← Real.exp_zero, Real.exp_le_exp]; exact sub_nonneg.mpr hi
    next => exact Real.exp_nonneg _
  | succ j ih =>
    let a := (∑ t ∈ T, f t) - L + j * (2 * mean f)
    have term (t : G) (_ : t ∈ univ) :
        iid (excess f L) j (insert t T) ≤ Real.exp a * Real.exp (f t) := by
      rw [← Real.exp_add]
      apply (ih (insert t T)).trans
      apply Real.exp_le_exp.mpr
      unfold a
      by_cases mem : t ∈ T
      · rw [insert_eq_of_mem mem]; exact le_add_of_nonneg_right (nn _)
      · rw [sum_insert mem]; exact le_of_eq (by ring)
    rw [iid,Nat.cast_succ,add_mul,one_mul,← add_assoc,Real.exp_add]
    apply (div_le_div_of_nonneg_right (sum_le_sum term) (Nat.cast_nonneg _)).trans
    rw [← mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (nonneg_exp nn le) (Real.exp_nonneg _)

/-- The peak estimate for any fixed weighted translate. Use
f(t) = s ρ(q-t) for a probability kernel of maximum at most 1/s. -/
theorem peak (ok : M.Valid x) (pos : 0 < M.holes.card)
    (nn : ∀ t, 0 ≤ f t) (le : ∀ t, f t ≤ 1) (L : ℝ) (j : ℕ) :
    forecast x (fun N => excess f L N.holes) j M ≤
      bias M.holes.card j + Real.exp (-L + j * (2 * mean f)) := by
  have mono : Monotone (excess f L) := by
    intro S T sub
    have h := sum_le_sum_of_subset_of_nonneg (show S ⊆ T from sub) (f:=f) (fun t _ _ => nn t)
    unfold excess
    split_ifs <;> norm_num
    all_goals linarith
  apply (increasing ok pos (excess f L) (fun S => by unfold excess; split <;> norm_num)
    (fun S => by unfold excess; split <;> norm_num) mono j).trans
  apply add_le_add le_rfl
  simpa only [sum_empty,zero_sub] using iid_excess nn le L j ∅

end ModularGame.Mixing
