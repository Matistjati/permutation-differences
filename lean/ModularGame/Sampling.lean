import ModularGame.Coset
import ModularGame.Scales

/-!
# Uniform hole pairs for a partial list with a path length bound

The adaptive decision tree applies to arbitrary target subsets. It
provides both a finite expectation and an actual trace attaining
at most that average.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]
  {x : I → G} {M : Matching I G} {A : Finset I} {c : ℝ} {D r n m : ℕ}

inductive Sample (x : I → G) (A : Finset I) : Matching I G → ℝ → Prop
  | leaf {M : Matching I G} (done : M.used = A) : Sample x A M 0
  | node {M : Matching I G} {i : I} (two : 1 < M.holes.card)
      (fresh : i ∉ M.used) (mem : i ∈ A) {c : G × G → ℝ}
      (children : ∀ p ∈ M.holes.offDiag, Sample x A (M.draw x i p) (c p)) :
      Sample x A M ((∑ p ∈ M.holes.offDiag, ((M.toll x i p:ℝ) + c p)) /
        M.holes.offDiag.card)

theorem sample_exists {M : Matching I G} (ok : M.Valid x) (sub : M.used ⊆ A)
    (lt : A.card < Fintype.card G) : ∃ c, Sample x A M c := by
  by_cases done : M.used = A
  · exact ⟨0,.leaf done⟩
  have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,done⟩)
  have miss : 0 < (A \ M.used).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨i,hi⟩ := card_pos.mp miss
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp hi
  have two : 1 < M.holes.card := by rw [ok.card_holes]; omega
  have next : ∀ p, ∃ d, p ∈ M.holes.offDiag → Sample x A (M.draw x i p) d := by
    intro p
    by_cases hp : p ∈ M.holes.offDiag
    · have h := (draw_exec ok fresh hp).valid ok
      obtain ⟨d,r⟩ := sample_exists h (insert_subset mem sub) lt
      exact ⟨d,fun _ => r⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose d child using next
  exact ⟨_,.node two fresh mem child⟩
termination_by Fintype.card G-M.used.card
decreasing_by rw [draw,extend_used,card_insert_of_notMem fresh]; omega

theorem Sample.trace (tree : Sample x A M c) (ok : M.Valid x) :
    ∃ N z, Exec x M N z ∧ N.Valid x ∧ N.used = A ∧ (z:ℝ) ≤ c := by
  induction tree with
  | leaf done => exact ⟨_,0,.nil _,ok,done,by simp⟩
  | @node M i two fresh _ c _ ih =>
    let f (p : G × G) := (M.toll x i p:ℝ) + c p
    have pos := pair_count_pos two
    have ne : M.holes.offDiag.Nonempty := card_pos.mp (by exact_mod_cast pos)
    obtain ⟨p,hp,best⟩ := exists_min_image M.holes.offDiag f ne
    obtain ⟨N,z,rest,valid,eq,cost⟩ := ih p hp ((draw_exec ok fresh hp).valid ok)
    refine ⟨N,_,(draw_exec ok fresh hp).trans rest,valid,eq,?_⟩
    rw [Nat.cast_add]
    refine (add_le_add le_rfl cost).trans ?_
    change f p ≤ (∑ q ∈ M.holes.offDiag, f q) / M.holes.offDiag.card
    rw [le_div_iff₀ pos,mul_comm]
    have h := sum_le_sum best
    rwa [sum_const,nsmul_eq_mul] at h

def allowance (n D r m : ℕ) :=
  (D:ℝ) * (min m r : ℕ) + (n:ℝ)^2 / r - (n:ℝ)^2 / (max m r : ℕ)

theorem allowance_lo (le : m ≤ r) : allowance n D r m = (D:ℝ)*m := by
  rw [allowance,min_eq_left le,max_eq_right le]
  ring

theorem allowance_step (two : 1 < m) (rp : 0 < r) :
    allowance n D r m - allowance n D r (m-1) =
      if m ≤ r then (D:ℝ) else (n:ℝ)^2 / (m * ((m:ℝ)-1)) := by
  split
  next h =>
    rw [allowance_lo h,allowance_lo (by omega : m-1 ≤ r),
      Nat.cast_sub (by omega),Nat.cast_one]
    ring
  next h =>
    have le : r ≤ m-1 := by omega
    rw [allowance,allowance,min_eq_right le,max_eq_left le,
      min_eq_right (by omega : r ≤ m),max_eq_left (by omega : r ≤ m),
      Nat.cast_sub (by omega),Nat.cast_one]
    have mp : 0 < (m:ℝ) := by positivity
    have prev : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast two)
    field_simp
    ring

theorem allowance_pos (n D r m : ℕ) (rp : 0 < r) : 0 ≤ allowance n D r m := by
  have le : (r:ℝ) ≤ (max m r:ℕ) := by exact_mod_cast le_max_right m r
  have small := div_le_div_of_nonneg_left (sq_nonneg (n:ℝ)) (Nat.cast_pos.mpr rp) le
  exact sub_nonneg.mpr (small.trans (le_add_of_nonneg_left (by positivity)))

theorem Sample.bound (tree : Sample x A M c) (ok : M.Valid x) (sub : M.used ⊆ A)
    (cap : ∀ N : Matching I G, N.Valid x → N.used ⊆ A →
      ∀ i p, N.toll x i p ≤ D) (rp : 0 < r) :
    c ≤ allowance (Fintype.card G) D r M.holes.card := by
  induction tree with
  | leaf _ => exact allowance_pos _ _ _ _ rp
  | @node M i two fresh mem c _ ih =>
    let b := allowance (Fintype.card G) D r (M.holes.card-1)
    have bound : ∀ p ∈ M.holes.offDiag, c p ≤ b := by
      intro p hp
      have step := draw_exec ok fresh hp
      have h := ih p hp (step.valid ok) (insert_subset mem sub)
      rw [draw_holes ok fresh hp] at h
      exact h
    have pos := pair_count_pos two
    have avg : (∑ p ∈ M.holes.offDiag, c p) / M.holes.offDiag.card ≤ b := by
      rw [div_le_iff₀ pos]
      simpa only [nsmul_eq_mul,mul_comm b] using sum_le_card_nsmul _ _ _ bound
    have toll : M.meanToll x i ≤ allowance (Fintype.card G) D r M.holes.card - b := by
      unfold b
      rw [allowance_step two rp]
      split
      · rw [meanToll,div_le_iff₀ pos]
        have h := sum_le_sum (s:=M.holes.offDiag) (fun p _ =>
          (Nat.cast_le.mpr (cap M ok sub i p) : (M.toll x i p:ℝ) ≤ D))
        rwa [sum_const,nsmul_eq_mul,mul_comm] at h
      · refine (mean_le_quotient ok i two).trans ?_
        have mt : (1:ℝ) < M.holes.card := by exact_mod_cast two
        refine div_le_div_of_nonneg_right ?_ (by have := sub_pos.mpr mt; positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ok.card_used_le) (by positivity)
    rw [sum_add_distrib,add_div]
    exact (add_le_add toll avg).trans (sub_add_cancel _ _).le

end ModularGame.Matching
