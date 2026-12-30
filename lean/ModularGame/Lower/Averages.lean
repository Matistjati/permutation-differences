import ModularGame.Lower.Potential

/-!
# Uniform-pair and neighbor averages

A disappearing width is bounded by the sum of the two selected widths.
Averaging over the revealed neighbor controls the growth of the sum of
squared widths.
-/
open Finset
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
open Action
variable {A : Type*} [DecidableEq A] {S : Finset A} {R : A → Gap}
    {d : Action A} {p : A × A} {u : Bool} {j : A} {n : ℝ}

omit [DecidableEq A] in
theorem pair_size (S : Finset A) : S.offDiag.card = S.card*(S.card-1) := by
  rw [offDiag_card,Nat.mul_sub,mul_one]
omit [DecidableEq A] in
theorem pair_nonempty (two : 1 < S.card) : S.offDiag.Nonempty := by
  obtain ⟨i,a,j,b,ne⟩ := one_lt_card.mp two
  exact ⟨(i,j),mem_offDiag.mpr ⟨a,b,ne⟩⟩
theorem erase_nonempty (two : 1 < S.card) (hj : j ∈ S) : (S.erase j).Nonempty :=
  card_pos.mp (by rw [card_erase_of_mem hj]; omega)

theorem marginals (two : 1 < S.card) (f : A → ℝ) :
    (𝔼 p ∈ S.offDiag, (f p.1 + f p.2)) = 2*(∑ i ∈ S, f i)/S.card := by
  have pm : 0 < (S.card:ℝ) := by positivity
  have h : 0 < ((S.card-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [expect_eq_sum_div_card,sum_add_distrib,sum_first,sum_second,nsmul_eq_mul,pair_size,Nat.cast_mul]
  field_simp
  ring

omit [DecidableEq A] in
/-- A nonnegative reward on a large subset gives a uniform lower bound. -/
theorem subset_reward {K : Finset A} {f : A → ℝ} {a r : ℝ}
    (pos : S.Nonempty) (sub : K ⊆ S) (nonneg : ∀ i ∈ S, 0 ≤ f i)
    (reward : ∀ i ∈ K, a ≤ f i) (ha : 0 ≤ a) (count : r*S.card ≤ K.card) :
    r*a ≤ 𝔼 i ∈ S, f i := by
  rw [expect_eq_sum_div_card,le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr pos))]
  calc
    _ = r*S.card*a := by ring
    _ ≤ K.card*a := by gcongr
    _ = ∑ _ ∈ K, a := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ K, f i := sum_le_sum reward
    _ ≤ ∑ i ∈ S, f i := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nonneg i hi)

theorem square_neighbor (fit : Fits R d u p) (hp : p ∈ S.offDiag) (two : 1 < S.card)
    (tot : (total S R:ℝ) = n) :
    ((S.card:ℝ)-1) * (𝔼 j ∈ S.erase d.lose, square (S.erase d.lose) (updated R d j)) ≤
      ((S.card:ℝ)-1) * square S R + 2*n*((R p.1).w + ((R p.2).w:ℝ)) := by
  have lose := (fit.active hp).2.1
  have h : (S.card:ℝ)-1 = (S.erase d.lose).card := by
    rw [card_erase_of_mem lose,Nat.cast_sub (by omega),Nat.cast_one]
  rw [h,card_mul_expect]
  have e : (∑ j ∈ S.erase d.lose, square (S.erase d.lose) (updated R d j)) =
      ∑ j ∈ S.erase d.lose, (square S R + 2*(R d.lose).w*(R j).w) :=
    sum_congr rfl fun _ hj => update_square fit hp hj
  rw [e,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have le : ∑ j ∈ S.erase d.lose, ((R j).w:ℝ) ≤ n := by
    rw [← tot,total,Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
  have w : ((R d.lose).w : ℝ) ≤ (R p.1).w + ((R p.2).w:ℝ) := by
    rcases fit.pair with t|t
    · have eq : d.lose=p.2 := congrArg Prod.snd t
      rw [eq]; simp
    · have eq : d.lose=p.1 := congrArg Prod.snd t
      rw [eq]; simp
  have pn : 0 ≤ n := by rw [← tot]; positivity
  exact add_le_add le_rfl (calc
    _ ≤ 2*((R d.lose).w:ℝ)*n := by gcongr
    _ = 2*n*((R d.lose).w:ℝ) := by ring
    _ ≤ _ := by gcongr)

theorem square_average (two : 1 < S.card) (tot : (total S R:ℝ) = n)
    (D : A × A → Action A) (fit : ∀ p, Fits R (D p) u p) :
    ((S.card:ℝ)-1) * (𝔼 p ∈ S.offDiag, 𝔼 j ∈ S.erase (D p).lose,
      square (S.erase (D p).lose) (updated R (D p) j)) ≤
      ((S.card:ℝ)-1) * square S R + 4*n^2/S.card := by
  rw [mul_expect]
  refine (expect_le_expect (fun p hp => square_neighbor (fit p) hp two tot)).trans_eq ?_
  rw [expect_add_distrib,expect_const (pair_nonempty two),← mul_expect,
    marginals two (fun i => (R i).w),← Nat.cast_sum]
  change _ + 2*n*(2*(total S R:ℝ)/S.card) = _
  rw [tot]
  ring

end ModularGame.Lower.Binary
