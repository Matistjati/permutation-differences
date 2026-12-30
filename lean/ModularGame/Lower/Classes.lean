import ModularGame.Lower.Averages

/-!
# Many mixed gaps or many gaps of each bias

A pointwise count charges each site to a small baseline, to a large
record, or to one of two named classes. Summing exposes the alternative
needed by the potential argument.
-/
open Finset
noncomputable section
namespace ModularGame.Lower.Binary

def zed (n m : ℝ) := n / (32*m)
def cap (n m : ℝ) := 256*n/m

variable {A : Type*} {S : Finset A} {R : A → Gap}
    {B z n m : ℝ} {i : A} {v : Bool}

def mixed (z : ℝ) (g : Gap) : Prop := z ≤ g.l ∧ z ≤ g.r
def bias (B z : ℝ) (g : Gap) : Prop := (g.w:ℝ) ≤ B ∧ (g.r:ℝ)+z ≤ g.l
open scoped Classical
def both (S : Finset A) (R : A → Gap) (z : ℝ) := S.filter fun i => mixed z (R i)
open scoped Classical
def highSet (S : Finset A) (R : A → Gap) (B z : ℝ) (v : Bool) :=
  S.filter fun i => bias B z ((R i).view v)

theorem both_view (v : Bool) (h : i ∈ both S R z) :
    z ≤ (((R i).view v).l:ℝ) := by
  obtain ⟨_,l,r⟩ := mem_filter.mp h
  cases v
  · exact l
  · exact r

open scoped Classical
theorem row_upper (g : Gap) (v : Bool) (pn : 0 ≤ z) (cap : 0 < B) :
    let l := ((g.view v).l:ℝ)
    let e := if mixed z g then B else 0
    let a := if bias B z (g.view v) then B else 0
    l ≤ 2*z + e + a + ((g.w:ℝ)^2/B) := by
  classical
  have bound : ((g.view v).l:ℝ) ≤ g.w := by
    rw [← Gap.w_view g v]
    exact_mod_cast (show (g.view v).l ≤ (g.view v).w by unfold Gap.w; omega)
  have tail : 0 ≤ (g.w:ℝ)^2/B := by positivity
  have light : (g.w:ℝ) ≤ B ∨ (g.w:ℝ) ≤ (g.w:ℝ)^2/B := by
    rcases le_total (g.w:ℝ) B with h|h
    · exact .inl h
    · exact .inr ((le_div_iff₀ cap).mpr (by nlinarith))
  dsimp only
  split_ifs with h _ h'
  · rcases light with h|h <;> linarith
  · rcases light with h|h <;> linarith
  · rcases light with h|h <;> linarith
  · rcases light with le|le
    · have a : ((g.view v).l:ℝ) < ((g.view v).r:ℝ) + z :=
        lt_of_not_ge (fun e => h' ⟨by simpa using le,e⟩)
      have b : ((g.view v).l:ℝ)<z ∨ ((g.view v).r:ℝ)<z := by
        unfold mixed at h
        cases v <;> simp only [Gap.view_true,Gap.view_false,Gap.rev] <;> grind
      rcases b with h|h <;> linarith
    · linarith

theorem mass_upper (S : Finset A) (R : A → Gap) (v : Bool) (pn : 0 ≤ z) (pc : 0 < B) :
    (mass S R v : ℝ) ≤ S.card*(2*z) + (both S R z).card*B +
      (highSet S R B z v).card*B + square S R/B := by
  classical
  have h := sum_le_sum (s:=S) (fun i _ => row_upper (R i) v pn pc)
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,← sum_filter,sum_const,nsmul_eq_mul] at h
  rw [mass,Nat.cast_sum,div_eq_mul_inv,← mul_assoc]
  exact h

theorem classes (S : Finset A) (R : A → Gap) (pn : 0 < n) (pm : 0 < S.card)
    (many : ∀ v, n ≤ 4*(mass S R v:ℝ)) (good : square S R ≤ 8*n^2/S.card) :
    S.card ≤ 8192*(both S R (zed n S.card)).card ∨
    ∀ v, S.card ≤ 8192*(highSet S R (cap n S.card) (zed n S.card) v).card := by
  have pos : 0 < (S.card:ℝ) := by positivity
  have pc : 0 < cap n S.card := by unfold cap; positivity
  have zn : 0 ≤ zed n S.card := by unfold zed; positivity
  have grow (K : Finset A) (few : ¬ S.card ≤ 8192*K.card) :
      (K.card:ℝ)*cap n S.card ≤ n/32 := by
    have le : 8192*(K.card:ℝ) ≤ S.card := by exact_mod_cast (le_of_not_ge few)
    unfold cap
    field_simp
    linarith
  have sq : square S R / cap n S.card ≤ n/32 := by
    refine (div_le_div_of_nonneg_right good pc.le).trans_eq ?_
    unfold cap
    field_simp
    ring
  have e : (S.card:ℝ)*(2*zed n S.card) = n/16 := by
    unfold zed
    field_simp
    ring
  by_cases mx : S.card ≤ 8192*(both S R (zed n S.card)).card
  · exact .inl mx
  right
  intro v
  by_contra few
  linarith [mass_upper S R v zn pc,many v,grow _ mx,grow _ few]

end ModularGame.Lower.Binary
