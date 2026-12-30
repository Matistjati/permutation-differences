import ModularGame.Lower.Intervals

/-!
# Balancing the omitted differences

The labels use a symmetric interval with one unmatched endpoint when d is
even. One marked state supplies the resulting counter correction. Its
displacement in the leading digit is balanced by 1 or 2 further states.
-/
open Finset Function
noncomputable section
namespace ModularGame.Lower.Digits

variable {n P k m d : ℕ}

def bal (d i : ℕ) : ℤ :=
  if min i d % 2 = 0 then -((min i d / 2:ℕ):ℤ) else 0
def label (d i : ℕ) := bal d (i+1) - bal d i

theorem bal_zero (d : ℕ) : bal d 0 = 0 := by simp [bal]
theorem label_zero (d : ℕ) : label d 0 = 0 := by
  simp only [label,bal_zero,sub_zero]
  unfold bal
  split <;> omega
theorem label_pad {i : ℕ} (h : d ≤ i) : label d i = 0 := by
  unfold label bal
  rw [min_eq_right (by omega : d ≤ i+1),min_eq_right h,sub_self]

theorem label_rec {i : ℕ} (h : i < d) :
    label d i = if i%2 = 0 then ((i/2:ℕ):ℤ) else -(((i+1)/2:ℕ):ℤ) := by
  unfold label bal
  rw [min_eq_left h,min_eq_left h.le]
  split <;> split <;> omega

theorem label_le (d i : ℕ) : |label d i| ≤ (d:ℤ) := by
  by_cases h : i<d
  · rw [label_rec h,abs_le]
    split <;> omega
  · simp [label_pad (le_of_not_gt h)]

theorem label_sum (m d : ℕ) : ∑ i : Fin m, label d i.val = bal d m := by
  rw [Fin.sum_univ_eq_sum_range (label d)]
  unfold label
  rw [sum_range_sub,bal_zero,sub_zero]

theorem bal_le (d m : ℕ) : |bal d m| ≤ (d:ℤ) := by
  rw [abs_le]
  unfold bal
  split <;> omega

def pending (n P k d i : ℕ) := addr n P k 0 0 (label d i)

theorem support [NeZero P] [NeZero k] (room : Room n P k) (dm : d ≤ m) (pd : 0 < d) (dk : d ≤ k) :
    (univ.image (fun i : Fin m => pending n P k d i.val)).card = d := by
  have e : (univ.image (fun i : Fin m => pending n P k d i.val)) = (range d).image (pending n P k d) := by
    ext x
    simp only [mem_image,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases h : i.val < d
      · exact ⟨i.val,h,rfl⟩
      · exact ⟨0,pd,by rw [pending,pending,label_zero,label_pad (le_of_not_gt h)]⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,h.trans_le dm⟩,rfl⟩
  have b (i : ℕ) : Bound P k 0 0 (label d i) :=
    ⟨by norm_num,by simp, by have := label_le d i; omega⟩
  rw [e,card_image_of_injOn,card_range]
  intro i hi j hj eq
  have f := (digits room (b i) (b j) eq).2.2
  rw [label_rec (mem_range.mp hi),label_rec (mem_range.mp hj)] at f
  split at f <;> split at f <;> omega

theorem balanced_kinds (m : ℕ) (hm : 2 ≤ m) : ∃ c : Fin m → Kind,
    (∑ i, offset (c i)) = 0 ∧ ∃! i, c i = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more m ih _ =>
    match m with
    | 0 =>
      refine ⟨![0,4],?_,?_⟩
      · decide
      · refine ⟨0,rfl,?_⟩
        decide
    | 1 =>
      refine ⟨![0,2,3],?_,?_⟩
      · decide
      · refine ⟨0,rfl,?_⟩
        decide
    | m+2 =>
      obtain ⟨c,h,i,g,un⟩ := ih (by omega)
      refine ⟨Fin.cons 1 (Fin.cons 2 c),?_,?_⟩
      · rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,h]
        decide
      · refine ⟨i.succ.succ,by simpa using g,?_⟩
        intro j
        refine Fin.cases (by simp [show (1:Kind) ≠ 0 by decide]) (fun k => ?_) j
        refine Fin.cases (by simp [show (2:Kind) ≠ 0 by decide]) (fun t => ?_) k
        simpa using un t

theorem sum_addr {I : Type*} [Fintype I] (n P k : ℕ) (A B : I → ℤ) :
    ∑ i, addr n P k (A i) 0 (B i) = addr n P k (∑ i, A i) 0 (∑ i, B i) := by
  simp [addr,raw,Int.cast_sum,mul_sum,sum_add_distrib]
end ModularGame.Lower.Digits
