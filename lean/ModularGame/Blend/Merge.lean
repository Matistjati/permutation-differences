import ModularGame.Blend.Round
import ModularGame.Frequency
import Mathlib.Logic.Equiv.Fintype

/-!
# Merging two permutations while controlling color deficits

Track the actual displacement of every edge, including repaired edges.
Additional occurrences can only help when lower bounds on color counts
are the goal. Thus a separate coordinate for a dummy color is optional.
-/
open Finset
noncomputable section
namespace ModularGame.Blend
variable {G : Type*} [DecidableEq G] [Fintype G]

def successor (A B : Equiv.Perm G) := A.trans B.symm

def select (A B : Equiv.Perm G) (T : Finset G) (i : G) := if i ∈ T then A i else B i

/-- Fill the unmatched sources and destinations after discarding each
conflicting choice of B. -/
theorem repair (A B : Equiv.Perm G) (T : Finset G) :
    ∃ C : Equiv.Perm G, ∀ i, i ∉ after (successor A B) T → C i = select A B T i := by
  let U := (after (successor A B) T)ᶜ
  have bad (i j : G) (hi : i ∈ T) (hj : j ∉ T) (eq : A i = B j) : j ∉ U := by
    intro e
    apply mem_compl.mp e
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,hi,by simp [successor,eq]⟩,hj⟩
  have inj : Set.InjOn (select A B T) ↑U := by
    intro i hi j hj eq
    unfold select at eq
    split at eq <;> split at eq
    · exact A.injective eq
    · exact (bad i j (by assumption) (by assumption) eq hj).elim
    · exact (bad j i (by assumption) (by assumption) eq.symm hi).elim
    · exact B.injective eq
  have good : Function.Injective (fun i : U => select A B T i) :=
    fun i j he => Subtype.ext (inj i.property j.property he)
  obtain ⟨C, hc⟩ := Equiv.Perm.exists_extending_pair
    (fun i : U => (i : G)) (fun i : U => select A B T i) Subtype.val_injective good
  exact ⟨C, fun i hi => hc ⟨i,mem_compl.mpr hi⟩⟩

variable [AddCommGroup G]

def color (A : Equiv.Perm G) (i : G) := A i - i
def wt (A : Equiv.Perm G) (a i : G) : ℚ := if color A i = a then 1 else 0
def count (A : Equiv.Perm G) (a : G) : ℚ := freq univ (color A) a
def columns (S : Finset G) (A B : Equiv.Perm G) (i : G) (a : S) :=
  wt A a i - wt B a i

theorem count_sum (A : Equiv.Perm G) (a : G) : count A a = ∑ i, wt A a i := by
  rw [count, freq, card_filter]
  simp [wt]

omit [Fintype G] in
theorem wt_nonneg (A : Equiv.Perm G) (a i : G) : 0 ≤ wt A a i := by
  unfold wt
  split <;> simp

theorem wt_total (A : Equiv.Perm G) (i : G) : ∑ a, wt A a i = 1 := by
  simp [wt]

def lost (A B : Equiv.Perm G) (D : Finset G) (a : G) :=
  ∑ i ∈ D, (wt A a i + wt B a i)

omit [Fintype G] in
theorem lost_nonneg (A B : Equiv.Perm G) (D : Finset G) (a : G) : 0 ≤ lost A B D a :=
  sum_nonneg fun i _ => add_nonneg (wt_nonneg A a i) (wt_nonneg B a i)

theorem lost_total (A B : Equiv.Perm G) (D : Finset G) :
    ∑ a, lost A B D a = 2 * (D.card : ℚ) := by
  unfold lost
  rw [sum_comm]
  simp only [sum_add_distrib, wt_total, sum_const, nsmul_eq_mul]
  ring

def discarded (A B : Equiv.Perm G) (u : G → ℚ) :=
  partials u ∪ after (successor A B) (ones u)

/-- Lower bounds on real displacement counts suffice. Discarding all
remaining fractional vertices and the conflicting transitions gives a
coordinatewise witness to the error. -/
theorem at_vertex {A B C : Equiv.Perm G} {u : G → ℚ}
    (box : ∀ i, InBox (u i))
    (ok : ∀ i, i ∉ after (successor A B) (ones u) → C i = select A B (ones u) i)
    (a i : G) :
    u i * (wt A a i - wt B a i) + wt B a i ≤
      wt C a i + if i ∈ discarded A B u then wt A a i + wt B a i else 0 := by
  by_cases hd : i ∈ discarded A B u
  · rw [ite_eq_left hd]
    have h1 := mul_le_mul_of_nonneg_right (box i).2 (wt_nonneg A a i)
    have h2 := mul_nonneg (box i).1 (wt_nonneg B a i)
    linarith [wt_nonneg C a i]
  · rw [ite_eq_right hd, add_zero]
    have eq := ok i (fun e => hd (mem_union_right _ e))
    have no : ¬ Fractional (u i) :=
      fun h => hd (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have alt : u i = 0 ∨ u i = 1 := by
      obtain ⟨h0,h1⟩ := box i
      by_cases h : u i = 0
      · exact .inl h
      · exact .inr (le_antisymm h1 (le_of_not_gt
          (fun e => no ⟨lt_of_le_of_ne h0 (fun e => h e.symm),e⟩)))
    rcases alt with e | e
    · by_cases lo : B i - i = a <;> simp [wt,color,eq,select,ones,e,lo]
    · by_cases hi : A i - i = a <;> simp [wt,color,eq,select,ones,e,hi]

def Merge (S : Finset G) (A B C : Equiv.Perm G) (α : ℚ) : Prop :=
  ∃ (L : Line (successor A B)) (z : G → ℚ),
    L.Rounded (columns S A B) (depth (Fintype.card G)) (fun _ => α) z ∧
    ∀ i, i ∉ after (successor A B) (ones z) → C i = select A B (ones z) i

/-- The repair estimate uses only the inequalities proved by the rounding.
It applies both to abstract rational elimination and to tableau pivots. -/
theorem finish (S : Finset G) (A B : Equiv.Perm G) (α : ℚ) (u : G → ℚ)
    (bounds : ∀ i, InBox (u i))
    (eq : (∑ i, u i • columns S A B i) = α • ∑ i, columns S A B i)
    (few : (partials u).card ≤ Fintype.card S)
    (cross : (cut (successor A B) (ones u)).card ≤ 4*Fintype.card S*depth (Fintype.card G)) :
    ∃ (C : Equiv.Perm G) (loss : G → ℚ),
      (∀ i, i ∉ after (successor A B) (ones u) → C i = select A B (ones u) i) ∧
      (∀ a, 0 ≤ loss a) ∧ (∑ a, loss a) ≤
        10 * (S.card : ℚ) * depth (Fintype.card G) ∧
      ∀ a ∈ S, α*count A a + (1-α)*count B a ≤ count C a + loss a := by
  let k := depth (Fintype.card G)
  obtain ⟨C, repair⟩ := repair A B (ones u)
  let D := discarded A B u
  refine ⟨C, lost A B D, repair, lost_nonneg A B D, ?_, ?_⟩
  · rw [lost_total]
    rw [Fintype.card_coe] at few cross
    rw [cut_after] at cross
    have le : D.card ≤ S.card + 4*S.card*k :=
      (card_union_le _ _).trans (Nat.add_le_add few cross)
    have pk : S.card ≤ S.card*k := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h : 2*D.card ≤ 10*S.card*k := by
      simp only [mul_assoc] at le ⊢
      omega
    exact_mod_cast h
  · intro a ha
    have line := congrFun eq (⟨a,ha⟩ : S)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, columns, sum_sub_distrib] at line
    have h := sum_le_sum (s := univ) (fun i _ => at_vertex bounds repair a i)
    rw [sum_add_distrib, sum_add_distrib, line, ← sum_filter] at h
    have base : univ.filter (fun i => i ∈ discarded A B u) = D := by ext; simp [D]
    rw [base] at h
    rw [count_sum, count_sum, count_sum, lost]
    linarith

theorem merge (S : Finset G) (pos : 0 < S.card) (A B : Equiv.Perm G)
    (α : ℚ) (box : InBox α) :
    ∃ (C : Equiv.Perm G) (loss : G → ℚ), Merge S A B C α ∧
      (∀ a, 0 ≤ loss a) ∧ (∑ a, loss a) ≤
        10 * (S.card : ℚ) * depth (Fintype.card G) ∧
      ∀ a ∈ S, α*count A a + (1-α)*count B a ≤ count C a + loss a := by
  have pd : 0 < Fintype.card S := by rw [Fintype.card_coe]; exact pos
  obtain ⟨L, u, run, bounds, eq, few, cross⟩ :=
    balanced (successor A B) (columns S A B) pd α box
  obtain ⟨C,loss,repair,rest⟩ := finish S A B α u bounds eq few cross
  exact ⟨C,loss,⟨L,u,run,repair⟩,rest⟩

end ModularGame.Blend
