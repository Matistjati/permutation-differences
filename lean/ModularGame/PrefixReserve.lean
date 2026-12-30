import ModularGame.BlockSchedule
import ModularGame.Blend

/-!
# Arranging the initial list by multiplicity layers

A parameter A allows a constant-factor relaxation of the support
hypothesis. For b holes to be left, it suffices that n ≤ A L b²
and either b or the support size is at least n/(A L²).
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Matching Levels

variable {G I : Type*} [DecidableEq G] [Fintype I] [Fintype G]
  {x : I → G} {n L b A k t c : ℕ}

structure Base (n L b S A : ℕ) : Prop where
  positive : 0 < L
  factor : 0 < A
  holes : 4 ≤ b
  low : n ≤ A*L*b^2
  high : n ≤ A * max b S * L^2

omit [Fintype G] in
theorem cutoff (x : I → G) (L Q : ℕ) :
    ∃ c ≤ Q, L*c ≤ (layer x c).card ∧
      (c < Q → (layer x (c+1)).card < L*(c+1)) := by
  let S := (range (Q+1)).filter (fun c => L*c ≤ (layer x c).card)
  have nonempty : S.Nonempty := ⟨0,by simp [S]⟩
  let c := S.max' nonempty
  have hc : c ∈ S := S.max'_mem nonempty
  obtain ⟨hc',enough⟩ := mem_filter.mp hc
  refine ⟨c,Nat.le_of_lt_succ (mem_range.mp hc'),enough,?_⟩
  intro small
  by_contra! h
  have hn : c+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have : c+1 ≤ c := le_max' S _ hn
  omega

theorem distinct (le : k ≤ (univ.image x).card) (v : G) : freq (pref x k) x v ≤ 1 := by
  have size : (univ.image x).card ≤ (layer x 1).card := by
    rw [layer_formula]
    calc
      _ = ∑ _ ∈ univ.image x, (1:ℕ) := by simp
      _ = ∑ d ∈ univ.image x, min 1 (freq univ x d) :=
        sum_congr rfl fun _ hd => (min_eq_left (freq_pos.mpr hd)).symm
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  exact (freq_mono (pref_sub (le.trans size)) x v).trans
    ((layer_freq x 1 v).le.trans (min_le_left _ _))

theorem quota_bound {S : ℕ} (base : Base n L b S A) (pos : 0 < k)
    (wide : S ≤ k) :
    quota k L * n ≤ (2*A*L) * (b+k)^2 := by
  have lp := base.positive
  by_cases small : k ≤ L
  · have one : quota k L = 1 := by rw [quota,Nat.div_eq_of_lt (by omega),zero_add]
    rw [one,one_mul]
    have a := Nat.mul_le_mul_left (A*L) (Nat.pow_le_pow_left (Nat.le_add_right b k) 2)
    have low := base.low
    linarith
  have cap := (quota_range pos lp).2
  have top : n ≤ A*(b+k)*L^2 := base.high.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (max_le (by omega) (by omega))))
  apply Nat.le_of_mul_le_mul_right _ lp
  have a := Nat.mul_le_mul (show quota k L * L ≤ 2*(b+k) by omega) top
  linarith

theorem controlled (base : Base (Fintype.card G) L b (univ.image x).card A)
    (bound : L*c ≤ (layer x c).card) (small : t ≤ (layer x c).card) :
    Controlled x t b (2*A*L) := by
  intro k pos le
  by_cases unique : k ≤ (univ.image x).card
  · refine ⟨1,by decide,distinct unique,?_⟩
    rw [one_mul]
    have a := Nat.mul_le_mul_left (A*L) (Nat.pow_le_pow_left (Nat.le_add_right b k) 2)
    have low := base.low
    linarith
  · exact ⟨quota k L,Nat.succ_pos _,prefix_cap base.positive bound (le.trans small),
      quota_bound base pos (le_of_not_ge unique)⟩

theorem reserve [DecidableEq I] (base : Base (Fintype.card G) L b (univ.image x).card A) :
    ∃ t ≤ Fintype.card I, Controlled x t b (2*A*L) ∧
      (Fintype.card G ≤ L*t ∨ ((pref x t)ᶜ.image x).card < L) := by
  let n := Fintype.card G
  let Q := n ⌈/⌉ (L^2)
  obtain ⟨c,le,good,fail⟩ := cutoff x L Q
  let t := min (layer x c).card (n ⌈/⌉ L)
  have small : t ≤ (layer x c).card := min_le_left _ _
  refine ⟨t,small.trans (card_le_univ _),controlled base good small,?_⟩
  by_cases full : n ≤ L*t
  · exact Or.inl full
  have lt : t < n ⌈/⌉ L := lt_of_not_ge (fun h => full
    ((ceilDiv_le_iff_le_mul base.positive).mp h))
  have eq : t = (layer x c).card := min_eq_left (by unfold t at lt; omega)
  have smaller : c < Q := by
    by_contra! h
    have low : Q*L^2 ≥ n := Few.ceil_lower (pow_pos base.positive 2) _
    have a := (Nat.mul_le_mul_left L h).trans good
    have b := Nat.mul_le_mul_left L a
    rw [eq] at full
    exact full (by linarith)
  apply Or.inr
  rw [eq,pref_eq_layer]
  exact Levels.outside_few (fail smaller)

end ModularGame.Block
