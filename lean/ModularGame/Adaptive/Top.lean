import ModularGame.DenseSums

/-!
# The j largest counts, including ties

A top set is any j-element subset on which all the counts are
at least as large as every omitted count. Its total is independent
of ties. This works over an unordered finite abelian group.
-/
open Finset
noncomputable section
namespace ModularGame.Adaptive

variable {G : Type*} [DecidableEq G] {W P U V : Finset G} {f : G → ℕ} {j : ℕ}

structure Top (f : G → ℕ) (W P : Finset G) (j : ℕ) : Prop where
  sub : P ⊆ W
  size : P.card = j
  high : ∀ a ∈ P, ∀ b ∈ W \ P, f b ≤ f a

theorem top (f : G → ℕ) (le : j ≤ W.card) : ∃ P, Top f W P j := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ j ih =>
    obtain ⟨P,h⟩ := ih (by omega)
    have pos : (W \ P).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset h.sub,h.size]
      omega
    obtain ⟨a,ha,large⟩ := exists_max_image _ f pos
    obtain ⟨aw,out⟩ := mem_sdiff.mp ha
    refine ⟨insert a P,insert_subset aw h.sub,by rw [card_insert_of_notMem out,h.size],?_⟩
    intro i hi b hb
    have old : b ∈ W \ P := sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _) hb
    rcases mem_insert.mp hi with rfl|sub
    · exact large b old
    exact h.high i sub b old

omit [DecidableEq G] in
theorem compare_sums (h : ∀ a ∈ U, ∀ b ∈ V, f b ≤ f a) :
    U.card * (∑ b ∈ V, f b) ≤ V.card * (∑ a ∈ U, f a) := by
  rw [← smul_eq_mul,← sum_const,mul_sum]
  exact sum_le_sum fun i hi => by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum (h i hi)

theorem Top.average (h : Top f W P j) :
    j * (∑ v ∈ W, f v) ≤ W.card * (∑ v ∈ P, f v) := by
  have cmp := compare_sums h.high
  rw [← h.size,← sum_sdiff h.sub,← card_sdiff_add_card_eq_card h.sub]
  linarith only [cmp]

theorem Top.maximal (h : Top f W P j) (sub : U ⊆ W) (small : U.card ≤ j) :
    (∑ v ∈ U, f v) ≤ ∑ v ∈ P, f v := by
  have le : (U \ P).card ≤ (P \ U).card := by
    rw [card_sdiff,card_sdiff,inter_comm U,h.size]
    omega
  have cmp : (P \ U).card * (∑ b ∈ U \ P, f b) ≤ (U \ P).card * (∑ a ∈ P \ U, f a) :=
    compare_sums (fun a ha b hb => h.high a (mem_sdiff.mp ha).1 b
      (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2⟩))
  have side : (∑ b ∈ U \ P, f b) ≤ ∑ a ∈ P \ U, f a := by
    by_cases zero : (P \ U).card = 0
    · have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero (le.trans_eq zero))
      rw [eq,sum_empty]
      exact Nat.zero_le _
    exact Nat.le_of_mul_le_mul_left (cmp.trans (Nat.mul_le_mul_right _ le)) (Nat.pos_of_ne_zero zero)
  have x := sum_inter_add_sum_sdiff U P f
  have y := sum_inter_add_sum_sdiff P U f
  rw [inter_comm U] at x
  omega

end ModularGame.Adaptive
