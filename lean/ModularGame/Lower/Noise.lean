import ModularGame.Lower.Coupling
import ModularGame.Lower.Budget

/-!
# Paying for the exceptional steps

One pending exceptional occurrence reserves sixteen units. An unclean
draw can cost at most sixteen units. Its chance is bounded by the two
uniform marginals. The bank growth estimate absorbs this second loss.
-/
open Finset
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
open Action Scene

variable {A I : Type*} [DecidableEq A] [DecidableEq I] {K S K' : Finset A}
    {e i : I} {L : List I} {p : A × A} {m n cost T : ℝ}

def reserve (e : I) (L : List I) : ℝ := if e ∈ L then 16 else 0
def debt (m : ℝ) (K : Finset A) (e : I) (L : List I) : ℝ := m-K.card + reserve e L
def fine (n m : ℝ) (K : Finset A) (e : I) (L : List I) := bank n m * debt m K e L
def absent (K : Finset A) (i : A) : ℝ := if i ∈ K then 0 else 1
def risk (n m : ℝ) (K : Finset A) (e : I) (L : List I) (p : A × A) :=
  bank n (m-1) * (debt m K e L + 16*(absent K p.1 + absent K p.2))

omit [DecidableEq A] in
theorem reserve_nonneg (e : I) (L : List I) : 0 ≤ reserve e L := by
  unfold reserve; split <;> norm_num

omit [DecidableEq A] in
theorem fine_nonneg (pn : 0 < n) (sub : K ⊆ S) (e : I) (L : List I) :
    0 ≤ fine n S.card K e L := by
  have b : (K.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
  exact mul_nonneg (bank_nonneg pn _) (add_nonneg (sub_nonneg.mpr b) (reserve_nonneg _ _))

omit [DecidableEq I] in
theorem absent_sum (sub : K ⊆ S) : ∑ i ∈ S, absent K i = (S.card:ℝ)-K.card := by
  have eq (i : A) : absent K i = 1 - if i ∈ K then (1:ℝ) else 0 := by
    unfold absent; split <;> norm_num
  simp only [eq,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show S.filter (· ∈ K) = K by ext i; simp; exact fun h => sub h]

theorem risk_mean (sub : K ⊆ S) (two : 1 < S.card) (pn : 0 < n) (e : I) (L : List I) :
    (𝔼 p ∈ S.offDiag, risk n S.card K e L p) ≤ fine n S.card K e L := by
  have pm : 1 < (S.card:ℝ) := by exact_mod_cast two
  have size : (K.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
  have z : 0 ≤ debt S.card K e L := add_nonneg (sub_nonneg.mpr size) (reserve_nonneg _ _)
  unfold risk fine
  rw [← mul_expect,expect_add_distrib,expect_const (pair_nonempty two),← mul_expect,
    marginals two (absent K),absent_sum sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bank_grow pn pm) z)
  rw [mul_assoc (bank _ _) (1+_)]
  apply mul_le_mul_of_nonneg_left _ (bank_nonneg pn _)
  rw [add_mul,one_mul]
  have h : (S.card:ℝ)-K.card ≤ debt S.card K e L :=
    le_add_of_nonneg_right (reserve_nonneg _ _)
  have pos : 0 < (S.card:ℝ) := by linarith
  calc
    _ = debt S.card K e L + 32/S.card*((S.card:ℝ)-K.card) := by ring
    _ ≤ _ := by gcongr

theorem point_noise (pn : 0 < n) (pm : 1 < m) (live : 0 < score n m)
    (fresh : i ∉ L) (counts : K.card ≤ K'.card + 1 + (if fault K e i p then 15 else 0))
    (ok : ¬fault K e i p → cost ≥ T) (small : 2*T ≤ 4*cap n m) (pos : 0 ≤ cost) :
    2*T + fine n (m-1) K' e L ≤ 2*cost + risk n m K e (i::L) p := by
  have b := bank_nonneg pn (m-1)
  have loss : debt (m-1) K' e L + (if fault K e i p then 1 else 0) ≤
      debt m K e (i::L) + 16*(absent K p.1 + absent K p.2) := by
    by_cases hit : fault K e i p
    · rw [ite_eq_left hit] at counts ⊢
      have z : (K.card:ℝ) ≤ (K'.card:ℝ)+1+15 := by exact_mod_cast counts
      unfold debt reserve absent
      rcases hit with rfl|a|a
      · simp only [List.mem_cons,fresh,true_or,ite_true,ite_false]
        split_ifs <;> linarith
      · rw [ite_eq_right a]
        simp only [List.mem_cons]
        split_ifs <;> first | linarith | tauto
      · rw [ite_eq_right a]
        simp only [List.mem_cons]
        split_ifs <;> first | linarith | tauto
    · rw [ite_eq_right hit,add_zero] at counts ⊢
      have z : (K.card:ℝ) ≤ (K'.card:ℝ)+1 := by exact_mod_cast counts
      have g : i ≠ e ∧ p.1 ∈ K ∧ p.2 ∈ K := by simpa [fault] using hit
      simp only [debt,reserve,absent,List.mem_cons,Ne.symm g.1,false_or,g.2.1,g.2.2,ite_true]
      linarith
  have h := mul_le_mul_of_nonneg_left loss b
  unfold fine risk
  by_cases hit : fault K e i p
  · rw [ite_eq_left hit,mul_add,mul_one] at h
    linarith [bank_covers pn pm live]
  · rw [ite_eq_right hit,add_zero] at h
    linarith [ok hit]

end ModularGame.Lower.Binary
