import ModularGame.Adaptive.Top
import ModularGame.Support.Main

/-!
# The least number J of top counts required by the frequent-value algorithm
-/
open Finset
noncomputable section
namespace ModularGame.Adaptive
open Support

variable {I G : Type*} [Fintype I] [DecidableEq G] {x : I → G} {j : ℕ}

def qualifies (x : I → G) (j : ℕ) :=
  ∃ P, Top (freq univ x) (univ.image x) P j ∧
    Fintype.card I ≤ (∑ v ∈ P, freq univ x v)*j

def J (x : I → G) := sInf {j | qualifies x j}

theorem minimal (h : qualifies x j) : J x ≤ j := Nat.sInf_le h

theorem sufficient (P : Finset G) (sub : P ⊆ univ.image x) (size : P.card ≤ j)
    (le : j ≤ support x) (mass : Fintype.card I ≤ (∑ v ∈ P, freq univ x v)*j) :
    qualifies x j := by
  obtain ⟨U,topU⟩ := top (W:=univ.image x) (freq univ x) le
  exact ⟨U,topU,mass.trans (Nat.mul_le_mul_right _ (topU.maximal sub size))⟩

theorem qualifies_all (x : I → G) (pos : 0 < Fintype.card I) : qualifies x (support x) := by
  have ne : Nonempty I := Fintype.card_pos_iff.mp pos
  have sp : 0 < support x := card_pos.mpr (univ_nonempty.image _)
  apply sufficient (univ.image x) Subset.rfl le_rfl le_rfl
  rw [freq_support,card_univ]
  exact Nat.le_mul_of_pos_right _ sp

theorem chosen (x : I → G) (pos : 0 < Fintype.card I) : qualifies x (J x) :=
  Nat.sInf_mem (s:={j | qualifies x j}) ⟨_,qualifies_all x pos⟩

theorem positive (x : I → G) (pos : 0 < Fintype.card I) : 0 < J x := by
  obtain ⟨_,_,mass⟩ := chosen x pos
  exact Nat.pos_of_mul_pos_left (pos.trans_le mass)

theorem at_most_support (x : I → G) (pos : 0 < Fintype.card I) : J x ≤ support x :=
  minimal (qualifies_all x pos)

theorem least_iff (pos : 0 < Fintype.card I) :
    J x ≤ j ↔ ∃ U ⊆ univ.image x, U.card ≤ j ∧ Fintype.card I ≤ (∑ v ∈ U, freq univ x v)*j := by
  constructor
  · intro h
    obtain ⟨U,t,mass⟩ := chosen x pos
    exact ⟨U,t.sub,t.size.le.trans h,mass.trans (Nat.mul_le_mul_left _ h)⟩
  rintro ⟨U,sub,sz,mass⟩
  rcases le_total j (support x) with le|le
  · exact minimal (sufficient U sub sz le mass)
  exact (at_most_support x pos).trans le

theorem compare_root (pos : 0 < Fintype.card I) (le : support x ≤ j^2) : J x ≤ j := by
  rcases le_total j (support x) with high|high
  · obtain ⟨U,t⟩ := top (W:=univ.image x) (freq univ x) high
    apply minimal
    refine ⟨U,t,?_⟩
    have low := t.average
    rw [freq_support,card_univ] at low
    change j*Fintype.card I ≤ support x*_ at low
    have jp : 0 < j := by
      have := (positive x pos).trans_le ((at_most_support x pos).trans le)
      exact Nat.pos_of_ne_zero (by intro eq; simp [eq] at this)
    apply Nat.le_of_mul_le_mul_left _ jp
    apply low.trans
    linarith only [Nat.mul_le_mul_right (∑ v ∈ U, freq univ x v) le]
  exact (at_most_support x pos).trans high

theorem square_root (x : I → G) (pos : 0 < Fintype.card I) :
    J x ≤ ⌈Real.sqrt (support x)⌉₊ := by
  apply compare_root pos
  exact_mod_cast (Real.sqrt_le_iff.mp (Nat.le_ceil (Real.sqrt (support x)))).2

theorem single (x : I → G) {v : G} (high : 0 < freq univ x v) :
    J x ≤ Fintype.card I ⌈/⌉ freq univ x v := by
  have p := freq_pos.mp high
  have pos : 0 < Fintype.card I :=
    high.trans_le ((card_filter_le _ _).trans_eq card_univ)
  apply (least_iff pos).mpr
  refine ⟨{v},singleton_subset_iff.mpr p,?_,?_⟩
  · rw [card_singleton]
    exact Few.ceil_pos high pos
  rw [sum_singleton,mul_comm]
  exact Few.ceil_lower high _

end ModularGame.Adaptive
