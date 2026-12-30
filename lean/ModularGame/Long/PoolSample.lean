import ModularGame.Long.Spin
import ModularGame.Support.Acquire

/-!
# Sampling a support without replacement

The next occurrence is uniform among the unused members of the
original population. This law never conditions on a Fourier test.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Support

variable {I : Type*} [DecidableEq I] {Z X : Finset I} {p : ℕ}

def deal (Z : Finset I) : Finset I → ℕ → (Finset I → ℝ) → ℝ
  | X, 0, f => f X
  | X, p+1, f => (∑ i ∈ Z \ X, deal Z (insert i X) p f) / (Z \ X).card

theorem deal_moment (sub : X ⊆ Z) (small : X.card+p ≤ Z.card) :
    Moment (fun T => T ⊆ Z ∧ T.card = X.card+p) 1 (deal Z X p) := by
  induction p generalizing X with
  | zero =>
    rw [add_zero]
    exact Moment.point (a:=X) ⟨sub,rfl⟩
  | succ p ih =>
    have pos : 0 < (Z \ X).card := by rw [card_sdiff_of_subset sub]; omega
    have children (i : I) (hi : i ∈ Z \ X) :
        Moment (fun T => T ⊆ Z ∧ T.card = X.card+(p+1)) 1 (deal Z (insert i X) p) := by
      obtain ⟨inside,fresh⟩ := mem_sdiff.mp hi
      have eq : X.card+(p+1) = (insert i X).card+p := by rw [card_insert_of_notMem fresh]; omega
      rw [eq]
      exact ih (insert_subset inside sub) (by rwa [← eq])
    have m := (Moment.sum (Z \ X) (p:=fun _ => 1) (eval:=fun i => deal Z (insert i X) p)
      children).div (Nat.cast_nonneg (α:=ℝ) (Z \ X).card)
    rw [sum_const,nsmul_eq_mul,mul_one,div_self (Nat.cast_pos.mpr pos).ne'] at m
    exact m

def samplePool (Z : Finset I) (p : ℕ) (small : 16*p ≤ Z.card) :
    Spin (fun T => T ⊆ Z ∧ T.card = p) :=
  ⟨1,deal Z ∅ p,zero_le_one,le_rfl,by
    simpa only [card_empty,zero_add] using
      deal_moment (empty_subset Z) (p:=p) (by rw [card_empty]; omega)⟩

theorem sample_mass (small : 16*p ≤ Z.card) : (samplePool Z p small).mass = 1 := rfl

theorem deal_mgf {Y : I → ℝ} (sub : X ⊆ Z) (small : 16*(X.card+p) ≤ Z.card)
    (bound : ∀ i, |Y i| ≤ 1) (low : ∑ i ∈ Z, Y i ≤ (Z.card:ℝ)/16) (C : ℝ) :
    deal Z X p (fun T => Real.exp (t*(∑ i ∈ T, Y i)+C)) ≤
      Real.exp (t*(∑ i ∈ X, Y i)+C+p*drift) := by
  induction p generalizing X with
  | zero => simp [deal]
  | succ p ih =>
    let base := t*(∑ i ∈ X,Y i)+C+p*drift
    have pos : 0 < (Z \ X).card := by rw [card_sdiff_of_subset sub]; omega
    have near : 16*(Z \ (Z \ X)).card ≤ Z.card := by
      rw [card_sdiff_of_subset sdiff_subset,card_sdiff_of_subset sub]
      omega
    have avg := mean_upper bound low sdiff_subset near pos
    have line (i : I) (hi : i ∈ Z \ X) :
        deal Z (insert i X) p (fun T => Real.exp (t*(∑ i ∈ T, Y i)+C)) ≤
          Real.exp (t*Y i+base) := by
      obtain ⟨inside,fresh⟩ := mem_sdiff.mp hi
      apply (ih (insert_subset inside sub) (by rw [card_insert_of_notMem fresh]; omega)).trans_eq
      rw [sum_insert fresh]
      unfold base
      congr 1
      ring
    rw [deal,div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm (Real.exp _)]
    apply (sum_le_sum line).trans
    apply (centered bound pos avg base).trans_eq
    unfold base
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc]

end ModularGame.Long
