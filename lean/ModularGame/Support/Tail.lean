import ModularGame.Support.Sampling

/-!
# Adaptive concentration for reference samples

A test bounded by one and of reference mean at most 1/16 has
conditional mean at most 1/6 on the eligible subset. A conditional
exponential moment bound at each actual exchange gives a tail
for the whole adaptive sample.
-/
open Finset
noncomputable section
namespace ModularGame.Support
open Matching Mixing Trade

def t : ℝ := 1/128

def drift : ℝ := t/6 + (3*t)^2/2

variable {G I : Type*} [DecidableEq I] {Z X U : Finset I} {Y : I → ℝ}

theorem mean_upper (bounded : ∀ i, |Y i| ≤ 1) (low : ∑ i ∈ Z, Y i ≤ (Z.card:ℝ)/16)
    (sub : U ⊆ Z) (near : 16*(Z \ U).card ≤ Z.card) (pos : 0 < U.card) :
    (∑ i ∈ U, Y i) / U.card ≤ 1/6 := by
  have rest : -((Z \ U).card:ℝ) ≤ ∑ i ∈ Z \ U, Y i := by
    have le := sum_le_sum (s:=Z \ U) (fun i _ => (abs_le.mp (bounded i)).1)
    simpa using le
  have eq : ((Z \ U).card:ℝ) + U.card = Z.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have small : 16*((Z \ U).card:ℝ) ≤ Z.card := by exact_mod_cast near
  rw [← sum_sdiff sub] at low
  rw [div_le_iff₀ (by positivity)]
  linarith

omit [DecidableEq I] in
theorem centered (bounded : ∀ i, |Y i| ≤ 1) (pos : 0 < U.card)
    (low : (∑ i ∈ U, Y i) / U.card ≤ 1/6) (C : ℝ) :
    ∑ i ∈ U, Real.exp (t*Y i+C) ≤ U.card * Real.exp (C+drift) := by
  let μ := (∑ i ∈ U, Y i) / U.card
  have small : |μ| ≤ 1 := by
    unfold μ
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) U.card),div_le_one (by positivity)]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s:=U) fun i _ => bounded i
  have diff (i : I) (_ : i ∈ U) : |Y i - μ| ≤ 3 :=
    (abs_sub _ _).trans (by linarith only [bounded i,small])
  have zero : ∑ i ∈ U, (Y i-μ) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,show μ = _ from rfl,
      mul_div_cancel₀ _ (show (U.card:ℝ) ≠ 0 by positivity),sub_self]
  have mgf := centered_exp U (fun i => Y i-μ) diff zero t
  have line (i : I) (_ : i ∈ U) :
      Real.exp (t*Y i+C) = Real.exp (t*μ+C)*Real.exp (t*(Y i-μ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [sum_congr rfl line,← mul_sum]
  apply (mul_le_mul_of_nonneg_left mgf (Real.exp_nonneg _)).trans
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold drift t μ
  linarith

variable [DecidableEq G] [Fintype G] [AddCommGroup G]
  {M : Matching I G} {x : I → G} {m d : ℕ} {j : I} {f : G → G → G}
  {i : G × G → I} {P : G × G → Matching I G} {eval : Law I G} {c : ℝ}

theorem Pickup.moment [Fintype I] (b : Pickup x Z M X j f i P) (a : Held x Z m M X)
    (size : Fintype.card I = Fintype.card G) (small : 16*m ≤ Z.card) (mp : 0 < m)
    (bounded : ∀ i, |Y i| ≤ 1) (low : ∑ i ∈ Z, Y i ≤ (Z.card:ℝ)/16) (C : ℝ) :
    (∑ p ∈ choices x Z M j f, Real.exp (t*Y (i p)+C)) ≤
      (choices x Z M j f).card * Real.exp (C+drift) := by
  let U := eligible Z M
  have near : 16*(Z \ U).card ≤ Z.card := (Nat.mul_le_mul_left _ (a.count size)).trans small
  have pos := (a.many size small mp).1
  have avg := mean_upper bounded low (show U ⊆ Z from inter_subset_left) near pos
  have eq : (choices x Z M j f).card = M.holes.card * U.card :=
    Trade.count a.ok b.pair inter_subset_right j
  rw [b.uniform a.ok (fun a => Real.exp (t*Y a+C)),eq,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (centered bounded pos avg C) (Nat.cast_nonneg _)

theorem Sampling.moment [Fintype I] (run : Sampling x Z m M X d eval c)
    (size : Fintype.card I = Fintype.card G) (small : 16*m ≤ Z.card) (mp : 0 < m)
    (bounded : ∀ i, |Y i| ≤ 1) (low : ∑ i ∈ Z, Y i ≤ (Z.card:ℝ)/16) (C : ℝ) :
    eval (fun _ T => Real.exp (t*(∑ i ∈ T, Y i)+C)) ≤
      Real.exp (t*(∑ i ∈ X, Y i)+C+d*drift) := by
  induction run with
  | done => simp
  | @next M X j f i P d child c a b pos step ih =>
    let base := t*(∑ i ∈ X,Y i)+C+d*drift
    have line (p : G × G) (hp : p ∈ choices x Z M j f) :
        child p (fun _ T => Real.exp (t*(∑ i ∈ T, Y i)+C)) ≤ Real.exp (t*Y (i p)+base) := by
      have out : i p ∉ X := disjoint_left.mp a.apart (mem_inter.mp (b.placed p hp).1).2
      apply (ih p hp).trans_eq
      rw [sum_insert out]
      unfold base
      congr 1
      ring
    rw [average,div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm (Real.exp _)]
    apply (sum_le_sum line).trans
    apply (b.moment a size small mp bounded low base).trans_eq
    unfold base
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem Sampling.tail [Fintype I] (run : Sampling x Z m M ∅ d eval c)
    (size : Fintype.card I = Fintype.card G) (small : 16*m ≤ Z.card) (mp : 0 < m)
    (bounded : ∀ i, |Y i| ≤ 1) (low : ∑ i ∈ Z, Y i ≤ (Z.card:ℝ)/16) :
    eval (fun _ T => if (d:ℝ)/4 < ∑ i ∈ T, Y i then 1 else 0) ≤ Real.exp (-d/4096) := by
  apply le_trans _ ((run.moment size small mp bounded low (-(t*d/4))).trans
    (Real.exp_le_exp.mpr (by
      unfold drift t
      rw [sum_empty]
      linarith only [Nat.cast_nonneg (α:=ℝ) d])))
  apply run.mono
  intro N T _ _
  split
  next h =>
    apply Real.one_le_exp_iff.mpr
    unfold t
    linarith
  exact Real.exp_nonneg _

end ModularGame.Support
