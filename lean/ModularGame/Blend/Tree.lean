import ModularGame.Blend.Pivot.Merge
import Mathlib.Tactic.Ring

/-!
# Balanced binary tree of approximate color counts

Leaf translations realize one color exactly. At each internal node the
mixing weight is the ratio of the two integer multiplicity totals.
Each node records the basis exchanges of the active dyadic intervals.
-/
open Finset
noncomputable section
namespace ModularGame.Blend
variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]

def mass (c : G → ℕ) (S : Finset G) : ℚ := ∑ a ∈ S, (c a : ℚ)

inductive Tree (c : G → ℕ) : Finset G → Equiv.Perm G → ℕ → Prop
  | leaf (a : G) : Tree c {a} (Equiv.addRight a) (Fintype.card G)
  | node {S T U : Finset G} {A B C : Equiv.Perm G} {z w : ℕ}
      (join : S = T ∪ U) (dis : Disjoint T U)
      (left : Tree c T A z) (right : Tree c U B w)
      (small₁ : 3*T.card ≤ 2*S.card) (small₂ : 3*U.card ≤ 2*S.card)
      (combine : Pivot.Merged S A B C (mass c T / mass c S) (∑ a ∈ S, c a)) :
      Tree c S C (z + w + Fintype.card G + S.card^4)

variable {c : G → ℕ} {S T U : Finset G} {A B C : Equiv.Perm G}

/-- A trace with a single precision cap at every node. The argument
q to the merge is the actual multiplicity of the current subset. -/
inductive BoundedTree (c : G → ℕ) (w : ℕ) : Finset G → Equiv.Perm G → ℕ → Prop
  | leaf (a : G) : BoundedTree c w {a} (Equiv.addRight a) (Fintype.card G)
  | node {S T U : Finset G} {A B C : Equiv.Perm G} {z z' : ℕ}
      (join : S = T ∪ U) (dis : Disjoint T U)
      (left : BoundedTree c w T A z) (right : BoundedTree c w U B z')
      (small₁ : 3*T.card ≤ 2*S.card) (small₂ : 3*U.card ≤ 2*S.card)
      (combine : Pivot.Merged S A B C (mass c T / mass c S) (∑ a ∈ S, c a))
      (width : Pivot.precision (Fintype.card G) (∑ a ∈ S, c a) = w) :
      BoundedTree c w S C (z + z' + Fintype.card G + S.card^4)

theorem Tree.precision {z : ℕ} (run : Tree c S A z)
    (low : ∑ a ∈ S, c a ≤ Fintype.card G) :
    BoundedTree c (depth (Fintype.card G)+1) S A z := by
  induction run with
  | leaf a => exact .leaf a
  | @node S T U A B C z z' join dis _ _ small₁ small₂ p left right =>
    have le := low
    rw [join,sum_union dis] at le
    exact .node join dis (left (by omega)) (right (by omega)) small₁ small₂ p
      (Pivot.precision_eq low)

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem mass_pos (p : 0 < S.card) (positive : ∀ a ∈ S, 0 < c a) : 0 < mass c S := by
  exact sum_pos (fun a ha => Nat.cast_pos.mpr (positive a ha)) (card_pos.mp p)

omit [Fintype G] [AddCommGroup G] in
theorem partition (two : 2 ≤ S.card) :
    ∃ T U, S = T ∪ U ∧ Disjoint T U ∧ 0 < T.card ∧ 0 < U.card ∧
      3*T.card ≤ 2*S.card ∧ 3*U.card ≤ 2*S.card := by
  obtain ⟨T, sub, cnt⟩ := exists_subset_card_eq (show S.card/2 ≤ S.card by omega)
  have := card_sdiff_add_card_eq_card sub
  exact ⟨T, S \ T, by rw [union_comm, sdiff_union_of_subset sub],
    disjoint_left.mpr (fun _ h e => (mem_sdiff.mp e).2 h),
    by omega, by omega, by omega, by omega⟩

private theorem fourth_cost {a b s : ℕ} (add : a+b=s) (a' : 3*a ≤ 2*s)
    (b' : 3*b ≤ 2*s) : 2*a^4 + 2*b^4 ≤ s^4 := by
  have sq₁ : 2*a^2 ≤ s^2 := by
    have := Nat.pow_le_pow_left a' 2
    nlinarith
  have sq₂ : 2*b^2 ≤ s^2 := by
    have := Nat.pow_le_pow_left b' 2
    nlinarith
  have sum : a^2+b^2 ≤ s^2 := by rw [← add]; nlinarith
  nlinarith [Nat.mul_le_mul_right (a^2) sq₁, Nat.mul_le_mul_right (b^2) sq₂,
    Nat.mul_le_mul_right (s^2) sum]

theorem Tree.cost {z : ℕ} (run : Tree c S A z) :
    z + Fintype.card G ≤ 2 * Fintype.card G * S.card + 2 * S.card^4 := by
  induction run with
  | leaf => simp; omega
  | @node S T U A B C z w join dis _ _ small₁ small₂ _ left right =>
    have add : T.card + U.card = S.card := by rw [join, card_union_of_disjoint dis]
    have := fourth_cost add small₁ small₂
    have eq : 2 * Fintype.card G * S.card =
        2 * Fintype.card G * T.card + 2 * Fintype.card G * U.card := by rw [← add, mul_add]
    omega

def Deficit (c : G → ℕ) (S : Finset G) (A : Equiv.Perm G) (e : G → ℚ) : Prop :=
  (∀ a, 0 ≤ e a) ∧ (∑ a, e a) ≤ 30 * (S.card : ℚ) * depth (Fintype.card G) ∧
    ∀ a ∈ S, (Fintype.card G : ℚ) * c a ≤ mass c S * (count A a + e a)

private theorem add_losses {α : ℚ} (box : InBox α)
    (small₁ : 3*T.card ≤ 2*S.card) (small₂ : 3*U.card ≤ 2*S.card)
    {e f l : G → ℚ} (left : Deficit c T A e) (right : Deficit c U B f)
    (loss : (∑ a, l a) ≤ 10 * (S.card : ℚ) * depth (Fintype.card G)) :
    (∑ a, (α * e a + (1-α)*f a + l a)) ≤ 30 * (S.card : ℚ) * depth (Fintype.card G) := by
  let k : ℚ := depth (Fintype.card G)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have bound {t : ℕ} (ht : 3*t ≤ 2*S.card) :
      30 * (t : ℚ) * k ≤ 20 * (S.card : ℚ) * k := by
    apply mul_le_mul_of_nonneg_right _ hk
    have h : 3*(t : ℚ) ≤ 2*(S.card : ℚ) := by exact_mod_cast ht
    linarith
  have he := left.2.1.trans (bound small₁)
  have hf := right.2.1.trans (bound small₂)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold k at he hf
  linarith [mul_le_mul_of_nonneg_left he box.1,
    mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr box.2)]

private theorem add_counts {α : ℚ} (total : 0 < mass c S)
    (join : S = T ∪ U) (ratio₁ : mass c S * α = mass c T)
    (ratio₂ : mass c S * (1-α) = mass c U) {e f l : G → ℚ}
    (left : Deficit c T A e) (right : Deficit c U B f)
    (colorwise : ∀ a ∈ S, α*count A a + (1-α)*count B a ≤ count C a + l a)
    (a : G) (ha : a ∈ S) :
    (Fintype.card G : ℚ)*c a ≤
      mass c S * (count C a + (α*e a + (1-α)*f a + l a)) := by
  calc
    _ ≤ mass c T * (count A a + e a) + mass c U * (count B a + f a) := by
      have l₀ : 0 ≤ mass c T * (count A a + e a) :=
        mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (add_nonneg (Nat.cast_nonneg _) (left.1 a))
      have r₀ : 0 ≤ mass c U * (count B a + f a) :=
        mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (add_nonneg (Nat.cast_nonneg _) (right.1 a))
      rw [join] at ha
      rcases mem_union.mp ha with ht | hu
      · exact (left.2.2 a ht).trans (le_add_of_nonneg_right r₀)
      · exact (right.2.2 a hu).trans (le_add_of_nonneg_left l₀)
    _ ≤ _ := by
      rw [← ratio₁, ← ratio₂, mul_assoc, mul_assoc, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ total.le
      linarith [colorwise a ha]

theorem translation (a : G) : count (Equiv.addRight a) a = Fintype.card G := by
  have eq : ∀ i : G, color (Equiv.addRight a) i = a := by
    intro i
    change i+a-i = a
    abel
  simp [count,freq,eq]

/-- Every node has total shortage at most 30 times its number of colors
times the dyadic depth. The bound includes all descendant errors. -/
theorem approximate (c : G → ℕ) {S : Finset G} (pos : 0 < S.card)
    (positive : ∀ a ∈ S, 0 < c a) :
    ∃ (A : Equiv.Perm G) (z : ℕ) (e : G → ℚ), Tree c S A z ∧ Deficit c S A e := by
  by_cases single : S.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp single
    refine ⟨_, _, fun _ => 0, .leaf a, fun _ => le_rfl, ?_, ?_⟩
    · simp
    · intro u hu
      rw [mem_singleton.mp hu, translation, mass, sum_singleton, add_zero, mul_comm]
  obtain ⟨T, U, join, dis, p, q, sm, sn⟩ := partition (by omega : 2 ≤ S.card)
  have st : T ⊆ S := by rw [join]; exact subset_union_left
  have su : U ⊆ S := by rw [join]; exact subset_union_right
  obtain ⟨A,z,e,left,err⟩ := approximate c p (fun a ha => positive a (st ha))
  obtain ⟨B,w,f,right,err'⟩ := approximate c q (fun a ha => positive a (su ha))
  have total := mass_pos pos positive
  have ma := mass_pos p (fun a ha => positive a (st ha))
  have mb := mass_pos q (fun a ha => positive a (su ha))
  have mt : mass c S = mass c T + mass c U := by
    unfold mass
    rw [join, sum_union dis]
  let α := mass c T / mass c S
  have h₁ : mass c S * α = mass c T := mul_div_cancel₀ _ total.ne'
  have h₂ : mass c S * (1-α) = mass c U := by rw [mul_sub, mul_one, h₁]; linarith
  have box : InBox α := ⟨div_nonneg ma.le total.le, (div_le_one total).mpr (by linarith)⟩
  have init : Pivot.Over ((∑ a ∈ S, c a : ℕ):ℤ) α := by
    refine ⟨((∑ a ∈ T, c a : ℕ):ℤ),?_⟩
    rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_sum,Nat.cast_sum]
    exact h₁
  have nz : 0 < ∑ a ∈ S, c a := sum_pos positive (card_pos.mp pos)
  obtain ⟨C, l, merge, hn, loss, colors⟩ := Pivot.merge S pos A B α box init nz
  refine ⟨C, _, fun a => α*e a + (1-α)*f a + l a,
    .node join dis left right sm sn merge, ?_, add_losses box sm sn err err' loss,
    add_counts total join h₁ h₂ err err' colors⟩
  intro a
  exact add_nonneg (add_nonneg (mul_nonneg box.1 (err.1 a))
    (mul_nonneg (sub_nonneg.mpr box.2) (err'.1 a))) (hn a)
termination_by S.card
decreasing_by all_goals omega

end ModularGame.Blend
