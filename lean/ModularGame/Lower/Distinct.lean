import ModularGame.Lower.Rays

/-!
# The extra saving from distinct holes

Keeping the missing diagonal in the second-moment proof replaces the
factor m(m−1) in the denominator by m². This gives a slightly stronger
estimate for the same sampling procedure.
-/
open Finset ModularGame.Matching
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower

/-- Subtracting the diagonal before applying Cauchy. -/
theorem off_product_le {G : Type*} [DecidableEq G] (H : Finset G) (f : G → ℕ) :
    H.card * (∑ p ∈ H.offDiag, f p.1*f p.2) ≤ (H.card-1) * (∑ s ∈ H, f s)^2 := by
  by_cases e : H.card=0
  · rw [e]; simp
  have full : (∑ p ∈ H.offDiag, f p.1*f p.2) + (∑ s ∈ H, (f s)^2) = (∑ s ∈ H, f s)^2 := by
    rw [Binary.sum_pairs,← sum_add_distrib,pow_two,Finset.sum_mul]
    refine sum_congr rfl fun s hs => ?_
    dsimp only
    rw [← mul_sum,pow_two,← mul_add,sum_erase_add _ _ hs]
  have cs := sum_mul_sq_le_sq_mul_sq H (fun _ => 1) f
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  have a := congrArg (fun y => H.card*y) full
  rw [Nat.mul_add] at a
  have b := congrArg (fun y => y*(∑ s ∈ H, f s)^2)
    (Nat.sub_add_cancel (by omega : 1 ≤ H.card))
  rw [Nat.add_mul,one_mul] at b
  omega

variable {I G J : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {M : Matching I G} {x : I → G} {K : Finset J} {y : J → G} {f : ℕ}

theorem distinct_square_sum (ok : M.Valid x) :
    M.holes.card * (∑ a : G, ∑ p ∈ M.holes.offDiag, short M x a p^2) ≤
      (M.holes.card-1) * (Fintype.card G * M.used.card^2) := by
  let c (h s : G) := (M.path x h s).card
  have ch (h : G) : M.holes.card * (∑ p ∈ M.holes.offDiag, c h p.1 * c h p.2) ≤
      (M.holes.card-1) * M.used.card^2 :=
    (off_product_le M.holes (c h)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (sum_path_le ok h M.holes id (fun _ hs => mem_holes.mp hs) (Set.injOn_id _)) _))
  have one (p : G × G) : ∑ a : G, short M x a p^2 ≤ ∑ h : G, c h p.1 * c h p.2 := by
    let e := Equiv.addRight (p.1+p.2)
    rw [← Equiv.sum_comp e (fun h => c h p.1 * c h p.2)]
    apply sum_le_sum
    intro a _
    rw [short_eq,pow_two,add_assoc]
    exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
  rw [sum_comm]
  refine (Nat.mul_le_mul_left _ (sum_le_sum (s:=M.holes.offDiag) (fun p _ => one p))).trans ?_
  rw [sum_comm,mul_sum]
  refine (sum_le_sum (s:=univ) (fun h _ => ch h)).trans_eq ?_
  rw [sum_const,card_univ,smul_eq_mul]
  ring

theorem distinct_weighted (ok : M.Valid x)
    (multi : ∀ a, (K.filter fun i => y i = a).card ≤ f) :
    M.holes.card * (∑ z ∈ K ×ˢ M.holes.offDiag, short M x (y z.1) z.2 ^ 2) ≤
      (M.holes.card-1) * (f * (Fintype.card G * M.used.card^2)) := by
  let v (a : G) := ∑ p ∈ M.holes.offDiag, short M x a p ^ 2
  rw [sum_product]
  change M.holes.card * (∑ i ∈ K, v (y i)) ≤ _
  rw [← sum_fiberwise_of_maps_to' (g:=y) (t:=univ) (fun _ _ => mem_univ _) v]
  have h : (∑ a : G, ∑ i ∈ K with y i = a, v a) ≤ f*(∑ a : G, v a) := by
    rw [mul_sum]
    exact sum_le_sum fun a _ => by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (multi a)
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [mul_left_comm,mul_left_comm (M.holes.card-1)]
  exact Nat.mul_le_mul_left _ (distinct_square_sum ok)


/-- The expected squared length, sampling from indices and distinct hole pairs. -/
def avgSquare (M : Matching I G) (x : I → G) (K : Finset J) (y : J → G) : ℝ :=
  (∑ z ∈ K ×ˢ M.holes.offDiag, (short M x (y z.1) z.2 : ℝ)^2) /
    (K ×ˢ M.holes.offDiag).card

theorem avgSquare_le (ok : M.Valid x) (two : 1 < M.holes.card) (hK : K.Nonempty)
    (multi : ∀ a, (K.filter fun i => y i = a).card ≤ f) :
    avgSquare M x K y ≤
      (f : ℝ) * (Fintype.card G * (M.used.card : ℝ)^2) /
        ((K.card : ℝ) * (M.holes.card : ℝ)^2) := by
  let T := K ×ˢ M.holes.offDiag
  have pm : 0 < (M.holes.card : ℝ)-1 := sub_pos.mpr (by exact_mod_cast two)
  have pm' : 0 < (M.holes.card : ℝ) := by linarith
  have kp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hK)
  have bound : (M.holes.card : ℝ) * (∑ z ∈ T, (short M x (y z.1) z.2 : ℝ)^2) ≤
      (M.holes.card - (1:ℝ)) * ((f:ℝ) * (Fintype.card G * (M.used.card:ℝ)^2)) := by
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub (by omega : 1 ≤ M.holes.card)]
    exact_mod_cast distinct_weighted ok multi
  rw [avgSquare,div_le_iff₀ (denom_pos two hK),denom two]
  refine ((mul_le_mul_iff_right₀ pm').mp ?_)
  refine bound.trans_eq ?_
  field_simp

theorem avgShort_avgSquare (two : 1 < M.holes.card) (hK : K.Nonempty)
    (x : I → G) (y : J → G) : avgShort M x K y ^ 2 ≤ avgSquare M x K y := by
  let T := K ×ˢ M.holes.offDiag
  have pos := denom_pos two hK
  rw [avgShort,div_pow,div_le_iff₀ (pow_pos pos 2)]
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun z => (short M x (y z.1) z.2 : ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  refine cs.trans_eq ?_
  dsimp only [T,avgSquare]
  field_simp

theorem avgShort_distinct (ok : M.Valid x) (two : 1 < M.holes.card) (hK : K.Nonempty)
    (multi : ∀ a, (K.filter fun i => y i = a).card ≤ f) :
    avgShort M x K y ≤ (M.used.card : ℝ) *
      Real.sqrt (((f : ℝ) * Fintype.card G) /
        ((K.card : ℝ) * (M.holes.card : ℝ)^2)) := by
  have h := Real.le_sqrt_of_sq_le ((avgShort_avgSquare two hK x y).trans
    (avgSquare_le ok two hK multi))
  rwa [← mul_assoc, mul_comm _ ((M.used.card : ℝ)^2), mul_div_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h

theorem avgShort_refined (ok : M.Valid x) (two : 1 < M.holes.card) {X : Finset G}
    (hX : X.Nonempty) :
    avgShort M x X id ≤ (M.used.card : ℝ) *
      min (1/2) (min ((Fintype.card G : ℝ) / ((M.holes.card : ℝ) * (M.holes.card - (1:ℝ))))
      (Real.sqrt ((Fintype.card G : ℝ) / ((X.card : ℝ) * (M.holes.card : ℝ)^2)))) := by
  have multi : ∀ a, (X.filter fun i => id i = a).card ≤ 1 := by
    intro a
    refine card_le_one.mpr fun _ hi _ hj => ?_
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have h := avgShort_distinct ok two hX multi
  rw [Nat.cast_one, one_mul] at h
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _), mul_min_of_nonneg _ _ (Nat.cast_nonneg _),
    ← mul_div_assoc, mul_one]
  exact le_min (avgShort_half ok two hX id) (le_min (avgShort_count ok two hX id) h)

end ModularGame.Lower
