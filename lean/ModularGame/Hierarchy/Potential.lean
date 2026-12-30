import ModularGame.Hierarchy.Retry

/-!
# Harmonic work and holes

The work credit uses the exact work to gain inequality. The
second harmonic term pays for holes pathwise, since a new hole
requires the loss of at least the threshold number of excess
edges. Remaining halving phases each receive a fixed budget.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy
open Few

theorem fractional {m v : ℕ} (a : ℕ) (small : v ≤ m) :
    (a:ℝ)/m * (↑(m-v:ℕ):ℝ) + credit a v ≤ credit a m := by
  have cmp (i : ℕ) (hi : i ∈ range (m-v)) :
      (a:ℝ)/m ≤ a/((↑(v+i:ℕ):ℝ)+1) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast (show v+i+1 ≤ m by have := mem_range.mp hi; omega)
  have size := sum_le_sum cmp
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at size
  have eq : credit a m = credit a v + ∑ i ∈ range (m-v), (a:ℝ)/((↑(v+i:ℕ):ℝ)+1) := by
    unfold credit
    rw [← sum_range_add,Nat.add_sub_of_le small]
  rw [eq,add_comm]
  exact add_le_add le_rfl size

def reserve (n L h : ℕ) := n*h + 2*(rate n L h + n*(3*L))*h

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {M N : State G} {g : G → ℕ} {q : Draw G} {L D h w : ℕ} {P : Profile G L}

def State.holes (M : State G) := Fintype.card G-M.S.card

def value (M : State G) (g : G → ℕ) (L D h : ℕ) :=
  credit (rate (Fintype.card G) L h) (M.error g) +
    (Fintype.card G:ℝ)*(credit (3*L) (M.error g) + (M.holes+2*L+1:ℕ)) +
    (reserve (Fintype.card G) L h : ℝ)*Nat.clog 2 D

theorem Improves.hole_bound (op : Improves M N g (cutoff (M.error g) L) w)
    (lp : 0 < L) (ep : 0 < M.error g) :
    (N.holes:ℝ) + credit (3*L) (N.error g) ≤ M.holes + credit (3*L) (M.error g) := by
  have mono := op.holes
  have base := op.progress
  have size : M.holes + (M.S.card-N.S.card) = N.holes := by
    unfold State.holes
    have := card_le_univ M.S
    omega
  have paid : (M.S.card-N.S.card)*M.error g ≤ 3*L*(M.error g - N.error g) := by
    rcases lt_or_eq_of_le mono with lt|eq
    · obtain ⟨le,drop⟩ := op.charge lt
      rw [show M.S.card-N.S.card=1 by omega,one_mul]
      exact (cutoff_bounds ep lp).2.1.trans (Nat.mul_le_mul_left _ (by omega))
    simp [eq]
  have work := pay ep (by omega : N.error g + (M.error g-N.error g) = M.error g) paid
  rw [← size,Nat.cast_add,add_assoc]
  exact add_le_add le_rfl work

theorem Improves.price (op : Improves M N g (cutoff (M.error g) L) w)
    (lp : 0 < L) (ep : 0 < M.error g) (D h : ℕ) :
    (rate (Fintype.card G) L h:ℝ)/M.error g * (↑(M.error g-N.error g:ℕ):ℝ) +
      value N g L D h ≤ value M g L D h := by
  have step := op.progress
  have frac := fractional (rate (Fintype.card G) L h)
    (by omega : N.error g ≤ M.error g)
  have rest := mul_le_mul_of_nonneg_left (op.hole_bound lp ep)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))
  unfold value
  simp only [Nat.cast_add] at *
  linarith only [frac,rest]

theorem TrialBound.mean (b : TrialBound M g L h q) (lp : 0 < L)
    (ep : 0 < M.error g) (D : ℕ) {c : Atom G → ℝ}
    (child : ∀ a ∈ q.good M g, c a ≤ value (q.next a.1) g L D h) :
    Retry.mean q.flat (q.good M g) q.fee c ≤ value M g L D h := by
  let A := rate (Fintype.card G) L h
  have each (a : Atom G) (ha : a ∈ q.good M g) :
      (A:ℝ)/M.error g * q.gain M g a.1 + c a ≤ value M g L D h := by
    obtain ⟨w,op⟩ := b.legal _ (Draw.inside (q.sub M g ha))
    exact (add_le_add le_rfl (child a ha)).trans (op.price lp ep D h)
  have sum := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,q.gain_total,sum_const,nsmul_eq_mul] at sum
  have work : (q.sum q.cost:ℝ) ≤ (A:ℝ)/M.error g * q.sum (q.gain M g) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast b.pay
  rw [Retry.mean,Draw.fee_total b.positive,div_le_iff₀ (Nat.cast_pos.mpr (b.success ep)),
    mul_comm (value M _ _ _ _)]
  exact (add_le_add work le_rfl).trans sum

def halve (D : ℕ) := D ⌈/⌉ 2

theorem halve_size (big : 1 < D) : 0 < halve D ∧ halve D < D ∧ D ≤ 2*halve D := by
  unfold halve
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem halve_height (big : 1 < D) : Nat.clog 2 D = Nat.clog 2 (halve D) + 1 := by
  rw [halve,Nat.ceilDiv_eq_add_pred_div]
  exact Nat.clog_of_two_le (by decide) big

theorem restart (clean : M.error (P.allow D) = 0) (large : L < D) :
    Limit P (halve D) M := by
  have big : 1 < D := by have := P.lp; omega
  intro d
  exact Or.inl ((State.zero clean d).trans (P.mono (halve_size big).2.2 d))

theorem restart_cost (clean : M.error (P.allow D) = 0) (large : L < D)
    (hp : 0 < h) (big : Fintype.card G < 2^h) :
    (↑(Fintype.card G*h:ℕ):ℝ) + value M (P.allow (halve D)) L (halve D) h ≤
      value M (P.allow D) L D h := by
  have small := (M.error_bound (P.allow (halve D))).trans big.le
  have work := credit_bound hp small (rate (Fintype.card G) L h)
  have holes := mul_le_mul_of_nonneg_left (credit_bound hp small (3*L))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))
  unfold value
  rw [clean,halve_height (D:=D) (by have := P.lp; omega)]
  simp only [show ∀ a, credit a 0 = 0 from fun a => by simp [credit],reserve]
  push_cast at *
  linarith only [work,holes]

end ModularGame.Hierarchy
