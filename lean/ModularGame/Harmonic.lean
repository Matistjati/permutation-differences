import ModularGame.FewBatch

/-!
# Harmonic charging of new labels and successful batches

A step from m to m-j holes costs at most aj/m. The credit assigned
to the j removed holes covers the cost. The total initial credit is
bounded by grouping the terms between consecutive powers of two.
-/
open Finset
noncomputable section
namespace ModularGame.Few

variable {a m j p v w n L u d : ℕ}

def credit (a m : ℕ) : ℝ := ∑ i ∈ range m, (a:ℝ)/(i+1)

def budget (u w : ℕ) := 8*u*w^11

def threshold (u w d : ℕ) := (4*budget u w) ⌈/⌉ d

theorem credit_nonneg (a m : ℕ) : 0 ≤ credit a m :=
  sum_nonneg fun _ _ => by positivity

theorem pay (mp : 0 < m) (delta : v+j = m) (bound : p*m ≤ a*j) :
    (p:ℝ) + credit a v ≤ credit a m := by
  have cmp (i : ℕ) (hi : i ∈ range j) :
      (a:ℝ)/m ≤ a/((↑(v+i:ℕ):ℝ)+1) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast (show v+i+1 ≤ m by have := mem_range.mp hi; omega)
  have size := sum_le_sum cmp
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc] at size
  have le : (p:ℝ) ≤ j*a/(m:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    rw [Nat.mul_comm a] at bound
    exact_mod_cast bound
  unfold credit
  rw [← delta,sum_range_add,add_comm (p:ℝ)]
  exact add_le_add le_rfl (le.trans size)

theorem dyadic (a w : ℕ) : credit a (2^w) ≤ (a:ℝ)*(w+1) := by
  induction w with
  | zero => simp [credit]
  | succ w ih =>
    let k := 2^w
    have le (i : ℕ) (_ : i ∈ range k) :
        (a:ℝ)/((↑(k+i:ℕ):ℝ)+1) ≤ a/(k:ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by unfold k; positivity)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have h := sum_le_card_nsmul _ _ _ le
    rw [card_range,nsmul_eq_mul,mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 by unfold k; positivity)] at h
    rw [Nat.pow_succ,Nat.mul_two,credit,sum_range_add,Nat.cast_succ]
    unfold credit at ih
    unfold k at h
    linarith

theorem credit_bound (wp : 0 < w) (big : m ≤ 2^w) (a : ℕ) :
    credit a m ≤ 2*(a:ℝ)*w := by
  have le : credit a m ≤ credit a (2^w) := sum_le_sum_of_subset_of_nonneg
    (range_mono big) (fun _ _ _ => by positivity)
  have pos : (1:ℝ) ≤ w := by exact_mod_cast wp
  have e := mul_le_mul_of_nonneg_left pos (Nat.cast_nonneg (α:=ℝ) a)
  linarith [dyadic a w]

theorem budget_bound (wp : 0 < w) (big : u ≤ 2^w) :
    credit (4*u*w^10) u ≤ budget u w := by
  apply (credit_bound wp big _).trans
  unfold budget
  push_cast
  exact le_of_eq (by ring)

namespace Stage

theorem copy_bound (s : Stage n L u m) (large : L ≤ d) (small : d ≤ scale L u m) :
    copies (scale L u m) d * d * m ≤ 4*u*L := by
  have a := Nat.mul_le_mul_right m (s.room large small).2.2
  have b := s.q_upper
  linarith

theorem copy_rate (s : Stage n L u m) (large : L ≤ d) (small : d ≤ scale L u m) :
    copies (scale L u m) d * m ≤ 4*u := by
  apply Nat.le_of_mul_le_mul_right _ s.lp
  have a := s.copy_bound large small
  have b := Nat.mul_le_mul_left (copies (scale L u m) d*m) large
  linarith

theorem supply_bound (s : Stage n L u m) (large : L ≤ d) (small : d ≤ scale L u m) :
    cap L m * copies (scale L u m) d * d ≤ 8*u := by
  apply Nat.le_of_mul_le_mul_right _ s.lp
  have a := s.copy_bound large small
  have b : cap L m * L ≤ 2*m := (ceil_upper m L).trans (by have := s.ml; omega)
  have c := Nat.mul_le_mul_right (copies (scale L u m) d*d) b
  linarith

theorem needed_le (s : Stage n L u m) (wp : 0 < w) (large : L ≤ d)
    {k : ℕ} (kp : 0 < k) (ku : k ≤ u) (half : k ≤ 2*d) :
    needed d (scale L u m) L m w ≤ threshold u w k := by
  apply Nat.le_of_mul_le_mul_right _ kp
  apply le_trans _ (ceil_lower kp (4*budget u w))
  unfold needed
  split
  next small =>
    have a := s.supply_bound large small
    have b := Nat.mul_le_mul_left (cap L m * copies (scale L u m) d * w^10) half
    have c := Nat.mul_le_mul_right (w^10) a
    have e : 1*(u*w^10) ≤ w*(u*w^10) := Nat.mul_le_mul_right _ wp
    have nn := Nat.zero_le (u*w^11)
    unfold budget
    linarith
  next =>
    have up := s.mp.trans_le s.initial
    have e : 1*u ≤ w^11*u := Nat.mul_le_mul_right _ (pow_pos wp 11)
    have h := s.initial
    unfold budget
    linarith

end Stage
end ModularGame.Few
