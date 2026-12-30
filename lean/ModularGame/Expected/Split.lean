import ModularGame.Hierarchy.Main
import ModularGame.Frequency

/-!
# A dichotomy at the fourth-root scale

Either a set of at most L values carries 1/L of the input, or at
least half the occurrences lie at values of multiplicity at most L².
-/
open Finset
noncomputable section
namespace ModularGame.Expected

variable {G I : Type*} [DecidableEq G] [Fintype G] [Fintype I] {x : I → G} {L : ℕ}

theorem split (x : I → G) (size : Fintype.card I = Fintype.card G)
    (np : 0 < Fintype.card G) (hi : Fintype.card G ≤ L^4) :
    (∃ Y : Finset G, Y.card ≤ L ∧ Fintype.card G ≤ (∑ d ∈ Y, freq univ x d)*L) ∨
    (∃ Z : Finset I, Fintype.card G ≤ 2*Z.card ∧ ∀ v, freq Z x v ≤ L^2) := by
  let H := univ.filter (fun v => L^2 < freq univ x v)
  have high (d : G) (hd : d ∈ H) : Fintype.card G ≤ L^2 * freq univ x d := by
    have le := (mem_filter.mp hd).2.le
    exact hi.trans ((le_of_eq (by ring : L^4 = L^2*L^2)).trans (Nat.mul_le_mul_left _ le))
  rcases le_or_gt (Fintype.card G) (2*∑ d ∈ H, freq univ x d) with heavy|light
  · have two : 2 ≤ L := by
      by_contra! h
      have small : L^4 ≤ L^2 := by interval_cases L <;> decide
      have empty : H = ∅ := by
        apply eq_empty_of_forall_notMem
        intro d hd
        have le : freq univ x d ≤ Fintype.card G := (card_le_univ _).trans size.le
        exact (mem_filter.mp hd).2.not_ge ((le.trans hi).trans small)
      simp [empty] at heavy
      omega
    obtain ⟨Y,_,few,enough⟩ := Hierarchy.frequent_subset two heavy high
    exact .inl ⟨Y,few,enough⟩
  let Z := univ.filter (fun i => x i ∉ H)
  refine .inr ⟨Z,?_,?_⟩
  · have count : (∑ d ∈ H, freq univ x d) + Z.card = Fintype.card G := by
      rw [show (∑ d ∈ H, freq univ x d) = _ from sum_card_fiberwise_eq_card_filter univ H x]
      exact (card_filter_add_card_filter_not (s:=univ) (fun i => x i ∈ H)).trans
        (card_univ.trans size)
    omega
  intro v
  unfold Z
  rw [freq_filtered univ x (fun d => d ∉ H)]
  split
  next h => simpa [H] using h
  exact Nat.zero_le _

end ModularGame.Expected
