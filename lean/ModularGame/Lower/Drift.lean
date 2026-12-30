import ModularGame.Lower.Reward

/-!
# One-step lower bound for the binary process

The squared widths enter with coefficient proportional to m. Their drift
pays for the possible failure of the mixed-gap estimate. The bounded
loss of one per step covers the early part of the order.
-/
open Finset
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
open Action

variable {A : Type*} [DecidableEq A] {S : Finset A} {R : A → Gap}
    {d : Action A} {u : Bool} {p : A × A} {j : A} {n : ℝ}

def value (n : ℝ) (S : Finset A) (R : A → Gap) :=
  energy (cap n S.card) S R - beta/n * (S.card*square S R)

def benefit (n : ℝ) (S : Finset A) (R : A → Gap) (d : Action A) (j : A) :=
  2*clipped (cap n S.card) R d +
    value n (S.erase d.lose) (updated R d j) - value n S R

theorem beta_pos : 0 < beta := by unfold beta; positivity

omit [DecidableEq A] in
theorem value_le (pn : 0 < n) (S : Finset A) (R : A → Gap) :
    value n S R ≤ total S R := by
  have sq : 0 ≤ square S R := by unfold square; positivity
  have := beta_pos
  exact (sub_le_self _ (by positivity)).trans (energy_le _ _ _)

theorem benefit_bound (fit : Fits R d u p) (hp : p ∈ S.offDiag) (hj : j ∈ S.erase d.lose)
    (two : 1 < S.card) (pn : 0 < n) :
    clipped (cap n S.card) R d + gain (cap n S.card) R d j + beta/n * (S.card*square S R)
      - beta/n * (((S.card:ℝ)-1)*square (S.erase d.lose) (updated R d j))
      ≤ benefit n S R d j := by
  have size : ((S.erase d.lose).card:ℝ) = S.card - (1:ℝ) := by
    rw [card_erase_of_mem (fit.active hp).2.1,Nat.cast_sub (by omega),Nat.cast_one]
  have larger : cap n S.card ≤ cap n (S.erase d.lose).card := by
    rw [size]
    unfold cap
    exact div_le_div_of_nonneg_left (by positivity)
      (sub_pos.mpr (by exact_mod_cast two)) (by linarith)
  have pay := potential fit hp hj (by unfold cap; positivity : 0 ≤ cap n S.card)
  have grow := energy_mono larger (S.erase d.lose) (updated R d j)
  unfold benefit value
  rw [size] at grow ⊢
  linarith

theorem benefit_neighbor (fit : Fits R d u p) (hp : p ∈ S.offDiag)
    (two : 1 < S.card) (pn : 0 < n) :
    bonus (cap n S.card) S R d + beta/n * (S.card*square S R)
      - beta/n * (((S.card:ℝ)-1)*(𝔼 j ∈ S.erase d.lose, square (S.erase d.lose) (updated R d j)))
      ≤ 𝔼 j ∈ S.erase d.lose, benefit n S R d j := by
  have le := expect_le_expect (fun _ hj => benefit_bound fit hp hj two pn)
  rw [expect_sub_distrib,expect_add_distrib,expect_const (erase_nonempty two (fit.active hp).2.1),
    ← mul_expect,← mul_expect] at le
  exact le

theorem benefit_base (two : 1 < S.card) (pn : 0 < n) (tot : (total S R:ℝ) = n)
    (D : A × A → Action A) (fit : ∀ p, Fits R (D p) u p) :
    (𝔼 p ∈ S.offDiag, bonus (cap n S.card) S R (D p)) + beta/n * square S R -
      4*beta*n/S.card ≤
    𝔼 p ∈ S.offDiag, 𝔼 j ∈ S.erase (D p).lose, benefit n S R (D p) j := by
  have le := expect_le_expect (fun p hp => benefit_neighbor (fit p) hp two pn)
  rw [expect_sub_distrib,expect_add_distrib,expect_const (pair_nonempty two),← mul_expect,
    ← mul_expect] at le
  have w := mul_le_mul_of_nonneg_left (square_average two tot D fit) (div_pos beta_pos pn).le
  have x : beta/n*(4*n^2/S.card) = 4*beta*n/S.card := by field_simp
  linarith

/-- Only need many sites of each type in the last eighth of the order. -/
theorem benefit_average (many : 32768 ≤ S.card) (pn : 0 < n) (tot : (total S R:ℝ) = n)
    (massive : 8*(S.card:ℝ) ≤ n → ∀ v, n ≤ 4*(mass S R v:ℝ))
    (D : A × A → Action A) (fit : ∀ p, Fits R (D p) u p) :
    beta*n/S.card - 1 ≤
    𝔼 p ∈ S.offDiag, 𝔼 j ∈ S.erase (D p).lose, benefit n S R (D p) j := by
  refine le_trans ?_ (benefit_base (by omega) pn tot D fit)
  have c := beta_pos
  have pos : 0 < (S.card:ℝ) := by positivity
  have h : 0 ≤ 𝔼 p ∈ S.offDiag, bonus (cap n S.card) S R (D p) :=
    expect_nonneg fun _ _ => bonus_nonneg (by unfold cap; positivity) _ _ _
  have g : 0 ≤ beta/n * square S R := by unfold square; positivity
  have small : 0 ≤ beta*n/S.card := by positivity
  have h4 : 4*beta*n/S.card = 4*(beta*n/S.card) := by ring
  have h8 : 8*beta*n/S.card = 8*(beta*n/S.card) := by ring
  by_cases late : 8*(S.card:ℝ) ≤ n
  · rcases le_total (square S R) (8*n^2/S.card) with good|bad
    · linarith [bonus_average many pn (massive late) good D fit]
    · have a := mul_le_mul_of_nonneg_left bad (div_pos c pn).le
      have e : beta/n*(8*n^2/S.card) = 8*beta*n/S.card := by field_simp
      linarith
  · have le : beta*n/S.card ≤ 8*beta := by
      rw [div_le_iff₀ pos]
      nlinarith
    have := (by norm_num [beta] : 40*beta ≤ 1)
    linarith

end ModularGame.Lower.Binary
