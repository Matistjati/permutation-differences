import ModularGame.FewSolution

/-!
# Preparing a block by randomizing the full hole set

For a fixed list X of pending indices, apply the translated peak
estimate to the normalized multiplicity function. A union bound
controls all possible destinations at once. The entire resulting
hole set may be used, provided both chosen holes are discarded after
each insertion.
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Energy Few Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G]
  {x : I → G} {X : Finset I} {H : Finset G} {n m B w r : ℕ}

def weight (X : Finset I) (x : I → G) (B : ℕ) (v t : G) :=
  (freq X x (v-t):ℝ)/B

def level (n m B w a : ℕ) : ℝ :=
  16*(w:ℝ) + steps m w * (2 * ((a:ℝ)/B/n))

def Good (x : I → G) (X : Finset I) (H : Finset G) (n m w r : ℕ) :=
  ∀ v, n * D H X x v ≤ 64*w*r*m^2

theorem weight_sum (x : I → G) (X : Finset I) (H : Finset G) (B : ℕ) (v : G) :
    ∑ t ∈ H, weight X x B v t = (D H X x v:ℝ)/B := by
  simp only [weight,D,Nat.cast_sum,← sum_div]

theorem low (np : 0 < n) (bp : 0 < B) (rp : 0 < r)
    (size : X.card ≤ m) (bound : B*n ≤ r*m^2)
    (small : ∀ v, ∑ t ∈ H, weight X x B v t ≤ level n m B w X.card) :
    Good x X H n m w r := by
  intro v
  have le := small v
  rw [weight_sum] at le
  unfold level steps at le
  push_cast at le
  field_simp at le
  have b : (B:ℝ)*n ≤ r*(m:ℝ)^2 := by exact_mod_cast bound
  have a : (X.card:ℝ) ≤ m := by exact_mod_cast size
  have p : (1:ℝ) ≤ r := by exact_mod_cast rp
  have b' := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) w)
  have a' := mul_le_mul_of_nonneg_left a (show 0 ≤ (m:ℝ)*w by positivity)
  have p' := mul_le_mul_of_nonneg_left p (show 0 ≤ (m:ℝ)^2*w by positivity)
  have nn : (0:ℝ) ≤ w*r*(m:ℝ)^2 := by positivity
  have result : (n:ℝ)*D H X x v ≤ 64*w*r*(m:ℝ)^2 := by linarith
  exact_mod_cast result

variable [Fintype G] {M : Matching I G}

theorem weight_mean (x : I → G) (X : Finset I) (B : ℕ) (v : G) :
    mean (weight X x B v) = (X.card:ℝ)/B/Fintype.card G := by
  have eq : ∑ t, freq X x (v-t) = X.card :=
    ((Equiv.subLeft v).sum_comp (freq X x)).trans (freq_sum X x)
  rw [mean,weight_sum,D,eq]

open scoped Classical in
def failure (x : I → G) (X : Finset I) (m w r : ℕ) (N : Matching I G) : ℝ :=
  if Good x X N.holes (Fintype.card G) m w r then 0 else 1

def flag (x : I → G) (X : Finset I) (m B w : ℕ) (v : G) (N : Matching I G) :=
  excess (weight X x B v) (level (Fintype.card G) m B w X.card) N.holes

theorem union (x : I → G) (N : Matching I G) (bp : 0 < B) (rp : 0 < r)
    (size : X.card ≤ m) (bound : B*Fintype.card G ≤ r*m^2) (w : ℕ) :
    failure x X m w r N ≤ ∑ v, flag x X m B w v N := by
  have nn (v : G) (_ : v ∈ univ) : 0 ≤ flag x X m B w v N :=
    by unfold flag excess; split <;> norm_num
  unfold failure
  split
  next => exact sum_nonneg nn
  next bad =>
    have h : ¬ ∀ v, ∑ t ∈ N.holes, weight X x B v t ≤
        level (Fintype.card G) m B w X.card :=
      fun small => bad (low Fintype.card_pos bp rp size bound small)
    push Not at h
    obtain ⟨v,hv⟩ := h
    have e : flag x X m B w v N = 1 := by unfold flag excess; rw [ite_eq_left hv.le]
    exact (le_of_eq e.symm).trans (single_le_sum nn (mem_univ v))

theorem one_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (cap : ∀ v, freq X x v ≤ B) (bp : 0 < B) (w : ℕ) (v : G) :
    forecast x (flag x X M.holes.card B w v) (steps M.holes.card w) M ≤
      decay w * M.holes.card + decay w := by
  have nn (t : G) : 0 ≤ weight X x B v t := by unfold weight; positivity
  have bd (t : G) : weight X x B v t ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (cap _))
  apply (Mixing.peak ok pos nn bd _ _).trans
  rw [weight_mean,bias_decay pos]
  unfold level decay
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith))

theorem peak_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (cap : ∀ v, freq X x v ≤ B)
    (bp : 0 < B) (rp : 0 < r) (size : X.card ≤ M.holes.card)
    (bound : B*Fintype.card G ≤ r*M.holes.card^2) :
    forecast x (failure x X M.holes.card w r) (steps M.holes.card w) M ≤ 1/2 := by
  apply (forecast_mono x (fun N => union x N bp rp size bound w) _ _).trans
  rw [forecast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun v _ => one_tail ok pos cap bp w v)).trans
  rw [card_univ,nsmul_eq_mul]
  have en : 0 ≤ envelope w := (Real.exp_pos _).le
  have dn : 0 ≤ decay w := (Real.exp_pos _).le
  have n := log_envelope big
  have m := log_envelope ((card_le_univ M.holes).trans_lt big)
  have one := one_envelope w
  have a := mul_le_mul n (add_le_add (mul_le_mul_of_nonneg_left m dn)
    (mul_le_mul_of_nonneg_left one dn)) (by positivity) en
  have b := mul_le_mul_of_nonneg_right one (show 0 ≤ envelope w ^ 2 * decay w by positivity)
  have c : 0 ≤ envelope w ^ 3 * decay w := by positivity
  linarith only [a,b,c,tail_product wl]

end ModularGame.Block
