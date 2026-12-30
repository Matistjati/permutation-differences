import ModularGame.Counting.Permanent

/-!
# The full support of the Cayley permanent

The result applies directly to an arbitrary exponent vector.
Construct its list of repeated labels, allowing zero multiplicities.
-/
open Finset
noncomputable section
namespace ModularGame.Counting

variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]

abbrev Copies (m : G →₀ ℕ) := Σ v : G, Fin (m v)

def repeatLabel (m : G →₀ ℕ) : Copies m → G := Sigma.fst

omit [DecidableEq G] [AddCommGroup G] in
theorem copy_count (m : G →₀ ℕ) : Fintype.card (Copies m) = ∑ v, m v := by
  simp only [Copies,Fintype.card_sigma,Fintype.card_fin]

omit [DecidableEq G] in
theorem repeat_sum (m : G →₀ ℕ) : ∑ i, repeatLabel m i = ∑ v, m v • v := by
  rw [Fintype.sum_sigma]
  simp [repeatLabel]

omit [AddCommGroup G] in
theorem repeat_freq (m : G →₀ ℕ) (v : G) : freq univ (repeatLabel m) v = m v := by
  rw [freq,card_filter,Fintype.sum_sigma,sum_eq_single v]
  · simp [repeatLabel]
  · intro w _ ne
    simp [repeatLabel,ne]
  simp

omit [AddCommGroup G] in
theorem repeat_exponent (m : G →₀ ℕ) : exponent (repeatLabel m) = m := by
  ext v
  rw [exponent_apply,repeat_freq]

theorem support_iff (m : G →₀ ℕ) :
    0 < (cayley G).permanent.coeff m ↔
      (∑ v, m v) = Fintype.card G ∧ (∑ v, m v • v) = 0 := by
  have specialize (mass : (∑ v, m v) = Fintype.card G) :
      0 < (cayley G).permanent.coeff m ↔ ∑ v, m v • v = 0 := by
    simpa only [repeat_exponent,repeat_sum] using occurs_iff ((copy_count m).trans mass) (repeatLabel m)
  constructor
  · intro h
    have pos : 0 < Nat.card (Contributor (repeatLabel m)) := by
      rwa [← coefficient,repeat_exponent]
    rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff] at pos
    obtain ⟨σ,eq⟩ := pos
    rw [repeat_exponent] at eq
    have mass : (∑ v, m v) = Fintype.card G := by
      rw [← eq]
      simp only [exponent_apply,freq_sum,card_univ]
    exact ⟨mass,(specialize mass).mp h⟩
  exact fun h => (specialize h.1).mpr h.2

theorem coefficient_lower (m : G →₀ ℕ) (size : (∑ v, m v) = Fintype.card G)
    (two : 1 < Fintype.card G) (zero : ∑ v, m v • v = 0) :
    (Fintype.card G).factorial * (Fintype.card G-1).factorial ≤
      (cayley G).permanent.coeff m * (∏ v, (m v).factorial) *
        (Fintype.card G-1)^(Fintype.card G-1) := by
  simpa only [repeat_exponent,repeat_freq] using permanent_lower ((copy_count m).trans size)
    two ((repeat_sum m).trans zero)

end ModularGame.Counting
