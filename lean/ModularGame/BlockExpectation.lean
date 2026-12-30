import ModularGame.BlockMean

/-!
# Unconditional expected path cost of a block

Use the summable tail of the peak estimate and the trivial bound for
the complementary event. The sampling rule requires no peak test.
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Matching Few Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {x : I → G} {X Y : Finset I} {M : Matching I G}
  {H P : Finset G} {w r fee B k : ℕ}

theorem Available.mean [DecidableEq I] (a : Available x X Y H P M)
    (estimate : Good x X H (Fintype.card G) H.card w r ∨ fee = Fintype.card G)
    (large : 4 ≤ H.card) (few : 4*X.card ≤ H.card) (sz : Y.card = k) :
    draws x k M Y P ≤ credit (512*Fintype.card G*w*r) k + (k:ℝ)*fee := by
  induction k generalizing M Y P with
  | zero => simp [draws,credit]
  | succ k ih =>
    let A := 512*Fintype.card G*w*r
    let C := credit A k + (k:ℝ)*fee
    have pos := a.supply large few (by omega)
    have later (p : I × G × G) (hp : p ∈ Options Y P) :
        draws x k (M.draw x p.1 p.2) (Y.erase p.1) (discard P p.2) ≤ C := by
      exact ih (a.child hp).2 (by rw [card_erase_of_mem (mem_product.mp hp).1,sz,Nat.add_sub_cancel])
    have work := sum_le_card_nsmul _ _ _ later
    rw [nsmul_eq_mul] at work
    have now : ∑ p ∈ Options Y P, (M.toll x p.1 p.2:ℝ) ≤
        P.offDiag.card * (A:ℝ) + (Options Y P).card * (fee:ℝ) := by
      exact_mod_cast a.immediate estimate large few
    rw [draws,div_le_iff₀ pos,sum_add_distrib]
    apply (add_le_add now work).trans
    change _ ≤ (credit A (k+1) + _)*(Options Y P).card
    unfold C credit Options
    rw [sum_range_succ,card_product,sz]
    push_cast
    exact le_of_eq (by field_simp; ring)

theorem tail_four (wp : 0 < w) : 2*envelope w ^ 4 * decay w ≤ 1 := by
  have eq : envelope w ^ 4 * decay w = Real.exp (-(12*(w:ℝ))) := by
    unfold envelope decay
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring_nf
  rw [mul_assoc,eq,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have p : (1:ℝ) ≤ w := by exact_mod_cast wp
  linarith [Real.add_one_le_exp (12*(w:ℝ))]

theorem rare (ok : M.Valid x) (pos : 0 < M.holes.card)
    (big : Fintype.card G < 2^w) (wp : 0 < w) (cap : ∀ v, freq X x v ≤ B)
    (bp : 0 < B) (rp : 0 < r) (size : X.card ≤ M.holes.card)
    (bound : B*Fintype.card G ≤ r*M.holes.card^2) :
    (Fintype.card G:ℝ)^2 *
      forecast x (failure x X M.holes.card w r) (steps M.holes.card w) M ≤ 1 := by
  have h := forecast_mono x (fun N => union x N bp rp size bound w) M (steps M.holes.card w)
  rw [forecast_sum] at h
  have le := h.trans (sum_le_card_nsmul _ _ _ (fun v _ => one_tail ok pos cap bp w v))
  rw [card_univ,nsmul_eq_mul] at le
  have en : 0 ≤ envelope w := (Real.exp_pos _).le
  have dn : 0 ≤ decay w := (Real.exp_pos _).le
  have n := log_envelope big
  have m := log_envelope ((card_le_univ M.holes).trans_lt big)
  have one := one_envelope w
  have a := mul_le_mul n (add_le_add (mul_le_mul_of_nonneg_left m dn)
    (mul_le_mul_of_nonneg_left one dn)) (by positivity) en
  rw [mul_one] at a
  have b := mul_le_mul (pow_le_pow_left₀ (by positivity) n 2) a (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans (b.trans (by linarith [tail_four wp]))

theorem linear (x : I → G) (f : Matching I G → ℝ) (M : Matching I G) (k : ℕ) (c : ℝ) :
    forecast x (fun N => c * f N) k M = c * forecast x f k M := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih => simp only [forecast,ih,← mul_sum,mul_div_assoc]

variable [DecidableEq I]

def expected (x : I → G) (X : Finset I) (w : ℕ) (M : Matching I G) :=
  cost x (steps M.holes.card w) M +
    forecast x (fun N => draws x X.card N X N.holes) (steps M.holes.card w) M

theorem expectation (ok : M.Valid x) (large : 4 ≤ M.holes.card)
    (big : Fintype.card G < 2^w) (wp : 0 < w) (cap : ∀ v, freq X x v ≤ B)
    (bp : 0 < B) (rp : 0 < r) (few : 4*X.card ≤ M.holes.card)
    (bound : B*Fintype.card G ≤ r*M.holes.card^2) (fresh : Disjoint M.used X) :
    expected x X w M ≤ (16:ℝ)*Fintype.card G*w + 2*(512*Fintype.card G*w*r)*w + 1 := by
  let c := credit (512*Fintype.card G*w*r) X.card
  let g := failure x X M.holes.card w r
  let n := (Fintype.card G:ℝ)
  have size : X.card ≤ M.holes.card := by omega
  have xn := size.trans (card_le_univ M.holes)
  have dom (N : Matching I G) (valid : N.Valid x) (same : N.used = M.used) :
      draws x X.card N X N.holes ≤ c + n^2*g N := by
    have eq : N.holes.card = M.holes.card := by rw [valid.card_holes,same,ok.card_holes]
    have a : Available x X X N.holes N.holes N :=
      ⟨valid,Subset.rfl,Subset.rfl,Subset.rfl,rfl,by rwa [same]⟩
    unfold g failure
    split
    next good =>
      rw [← eq] at good large few
      simpa only [Nat.cast_zero,mul_zero] using
        a.mean (fee:=0) (Or.inl good) large few rfl
    next =>
      rw [← eq] at large few
      apply (a.mean (w:=w) (r:=r) (fee:=Fintype.card G) (Or.inr rfl) large few rfl).trans
      rw [mul_one,sq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr xn) (by positivity))
  have pos : 0 < M.holes.card := by omega
  have le := Append.compare_used ok dom (steps M.holes.card w)
  rw [forecast_add,Append.forecast_const ok pos,linear] at le
  have tail : n^2 * forecast x g (steps M.holes.card w) M ≤ 1 :=
    rare ok pos big wp cap bp rp size bound
  have h := credit_bound wp (xn.trans big.le) (512*Fintype.card G*w*r)
  unfold expected
  apply (add_le_add (flip_work ok pos w) le).trans
  unfold c
  push_cast at h ⊢
  linarith

end ModularGame.Block
