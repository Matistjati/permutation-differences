import ModularGame.Lower.Classes

/-!
# A uniform reward from the two types of clean records

A pair of mixed records pays directly. A pair with positive excess
has a long departing gap. Any outside neighbor with excess in the
required orientation then contributes to the potential.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace ModularGame.Lower.Binary
open Action

variable {A : Type*} [DecidableEq A] {S : Finset A} {R : A → Gap}
    {B z n : ℝ} {d : Action A} {u : Bool} {p : A × A}

def bonus (B : ℝ) (S : Finset A) (R : A → Gap) (d : Action A) :=
  𝔼 j ∈ S.erase d.lose, (clipped B R d + gain B R d j)

theorem bonus_nonneg (h : 0 ≤ B) (S : Finset A) (R : A → Gap) (d : Action A) :
    0 ≤ bonus B S R d := by
  apply expect_nonneg
  exact fun _ _ => add_nonneg (by unfold clipped; positivity) (gain_nonneg _ _ _ _)

omit [DecidableEq A] in
theorem Fits_inside {W : Finset A} (fit : Fits R d u p) (h : p ∈ W.offDiag) :
    d.lose ∈ W := (fit.active h).2.1

theorem direct_bonus (fit : Fits R d u p) (hp : p ∈ S.offDiag) (two : 1 < S.card)
    (mixed : p ∈ (both S R z).offDiag) (zb : z ≤ 2*B) :
    z ≤ bonus B S R d := by
  have large := both_view d.front (Fits_inside fit mixed)
  have pay : z ≤ clipped B R d := by
    refine le_min (large.trans ?_) zb
    exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  exact le_expect (erase_nonempty two (Fits_inside fit hp)) fun j _ =>
    pay.trans (le_add_of_nonneg_right (gain_nonneg _ _ _ _))

theorem transfer_bonus (fit : Fits R d u p) (hp : p ∈ S.offDiag)
    (many : 32768 ≤ S.card) (pos : 0 ≤ z) (pc : 0 ≤ B)
    (heavy : p ∈ (highSet S R B z false).offDiag)
    (counts : ∀ v, S.card ≤ 8192*(highSet S R B z v).card) :
    1/16384*z ≤ bonus B S R d := by
  let V := highSet S R B z d.front
  let W := (V.erase d.lose).erase d.win
  have sub : W ⊆ S.erase d.lose := (erase_subset _ _).trans (erase_subset_erase _
    (show V ⊆ S from filter_subset _ _))
  have large : z ≤ ((R d.lose).w:ℝ) := by
    have hh := (mem_filter.mp (Fits_inside fit heavy)).2.2
    rw [Gap.view_false] at hh
    unfold Gap.w
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (R d.lose).r]
  have fraction : 1/16384*((S.erase d.lose).card:ℝ) ≤ W.card := by
    have l₀ : S.card ≤ 8192*V.card := counts d.front
    have l₃ : (S.erase d.lose).card ≤ S.card := card_erase_le
    have l₄ : V.card ≤ (V.erase d.lose).card+1 := by
      by_cases h : d.lose ∈ V
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    have l₅ : (V.erase d.lose).card ≤ W.card+1 := by
      unfold W
      by_cases h : d.win ∈ V.erase d.lose
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    rw [one_div,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<16384)]
    exact_mod_cast (show (S.erase d.lose).card ≤ 16384*W.card by omega)
  refine subset_reward (erase_nonempty (by omega) (Fits_inside fit hp)) sub
    (fun j _ => add_nonneg (by unfold clipped; positivity) (gain_nonneg _ _ _ _)) ?_ pos fraction
  intro j hj
  obtain ⟨nw,h⟩ := mem_erase.mp hj
  have hv := (mem_erase.mp h).2
  obtain ⟨light,excess⟩ := (mem_filter.mp hv).2
  rw [Gap.w_view] at light
  have le : z ≤ gain B R d j := gain_ge nw light large excess
  exact le.trans (le_add_of_nonneg_left (by unfold clipped; positivity))


omit [DecidableEq A] in
theorem pair_fraction {W : Finset A} (many : 32768 ≤ S.card) (count : S.card ≤ 8192*W.card) :
    1/(16384:ℝ)^2*S.offDiag.card ≤ W.offDiag.card := by
  rw [one_div,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<16384^2),pair_size,pair_size]
  have h := Nat.mul_le_mul (show S.card ≤ 16384*W.card by omega)
    (show S.card-1 ≤ 16384*(W.card-1) by omega)
  rw [mul_mul_mul_comm,← sq] at h
  exact_mod_cast h

def beta : ℝ := 1/2^50

theorem bonus_average (many : 32768 ≤ S.card) (pn : 0 < n)
    (massive : ∀ v, n ≤ 4*(mass S R v:ℝ)) (good : square S R ≤ 8*n^2/S.card)
    (D : A × A → Action A) (fit : ∀ p, Fits R (D p) u p) :
    8*beta*n/S.card ≤ 𝔼 p ∈ S.offDiag, bonus (cap n S.card) S R (D p) := by
  let z := zed n S.card
  let B := cap n S.card
  have pm : 0 < (S.card:ℝ) := by positivity
  have pz : 0 ≤ z := by unfold z zed; positivity
  have pc : 0 ≤ B := by unfold B cap; positivity
  have zb : z ≤ 2*B := by unfold z B zed cap; field_simp; norm_num
  have large : ∃ W : Finset A, W ⊆ S ∧ S.card ≤ 8192*W.card ∧
      ∀ p ∈ W.offDiag, 1/16384*z ≤ bonus B S R (D p) := by
    rcases classes S R pn (by omega) massive good with mx|counts
    · have sub : both S R z ⊆ S := filter_subset _ _
      refine ⟨_,sub,mx,?_⟩
      intro p hp
      have inside := mem_offDiag.mp hp
      have h := direct_bonus (fit p)
        (mem_offDiag.mpr ⟨sub inside.1,sub inside.2.1,inside.2.2⟩) (by omega) hp zb
      exact le_trans (by linarith : 1/16384*z ≤ z) h
    · have sub : highSet S R B z false ⊆ S := filter_subset _ _
      refine ⟨_,sub,counts false,?_⟩
      intro p hp
      have inside := mem_offDiag.mp hp
      exact transfer_bonus (fit p)
        (mem_offDiag.mpr ⟨sub inside.1,sub inside.2.1,inside.2.2⟩) many pz pc hp counts
  obtain ⟨W,sub,count,cost⟩ := large
  have sub' : W.offDiag ⊆ S.offDiag := by
    intro p hp
    have inside := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨sub inside.1,sub inside.2.1,inside.2.2⟩
  have eq : 8*beta*n/S.card = 1/(16384:ℝ)^2*(1/16384*z) := by
    unfold beta z zed
    ring
  rw [eq]
  exact subset_reward (pair_nonempty (by omega)) sub' (fun p _ => bonus_nonneg pc _ _ _)
    cost (by positivity) (pair_fraction many count)

end ModularGame.Lower.Binary
