import ModularGame.Blend.Pivot.Final
import ModularGame.Blend.Pivot.Bits

/-!
# Compressing the active intervals

The input uses a common denominator Q. After processing exactly
the active indices, a single updated denominator R works for the
new coefficients and is a multiple of Q. Inactive coefficients
can thus be carried into the next level unchanged.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot
variable {K : Type*} [DecidableEq K] [Fintype K] {n t w : ℕ} {Q R : ℤ}

def Integer (n : ℕ) (g : K → ℚ) :=
  ∀ c, ∃ z : ℤ, (z:ℚ) = g c ∧ z.natAbs ≤ n

def Block (n : ℕ) (A : Finset ℕ) (F : ℕ → K → ℚ) (a b : ℕ → ℚ) :=
  ∃ H : A → K → ℤ, (∀ j c, (H j c:ℚ) = F j c ∧ (H j c).natAbs ≤ n) ∧
    Compressed H (fun j => a j) (fun j => b j)

variable {A : Finset ℕ} {F : ℕ → K → ℚ} {a b : ℕ → ℚ}

theorem Block.sound (act : Block n A F a b) :
    (∀ i ∈ A, InBox (b i)) ∧ (∑ j ∈ A, b j • F j) = ∑ j ∈ A, a j • F j ∧
      (A.filter (fun j => Fractional (b j))).card ≤ Fintype.card K := by
  obtain ⟨H,eq,run⟩ := act
  obtain ⟨box,weight,few⟩ := run.sound
  refine ⟨fun i hi => box ⟨i,hi⟩,?_,?_⟩
  · funext c
    have same := weight c
    simp_rw [fun j => (eq j c).1] at same
    rw [← sum_attach A (fun j => b j • F j),← sum_attach A (fun j => a j • F j)]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact same
  let S := univ.filter (fun j : A => Fractional (b j))
  have sub : A.filter (fun j => Fractional (b j)) ⊆ S.image Subtype.val := by
    intro i hi
    obtain ⟨mem,frac⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨⟨i,mem⟩,mem_filter.mpr ⟨mem_univ _,frac⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans few)

theorem block (A : Finset ℕ) (F : ℕ → K → ℚ) (a : ℕ → ℚ)
    (int : ∀ j ∈ A, Integer n (F j)) (pos : 0 < n) (dim : Fintype.card K ≤ 2*n)
    (word : 2*n ≤ 2^w) (old : Fits (Fintype.card K) w t Q)
    (box : ∀ j ∈ A, InBox (a j)) (given : ∀ j ∈ A, Over Q (a j)) :
    ∃ b R, Block n A F a b ∧ Fits (Fintype.card K) w (t+1) R ∧
      Q ∣ R ∧ ∀ j ∈ A, Over R (b j) := by
  choose H eq using fun j : A => int j j.property
  obtain ⟨v,run⟩ := compact H (fun j => a j) (fun j => box j j.property)
  let b := Function.extend (@Subtype.val ℕ (· ∈ A)) v a
  have restrict (j : A) : b j = v j :=
    Subtype.val_injective.extend_apply v a j
  have act : Block n A F a b := by
    refine ⟨H,eq,?_⟩
    simp_rw [restrict]
    exact run
  obtain ⟨k,x,steps,out⟩ := run
  have cap (c : K) (j : K ⊕ ↥A) : (table H c j).natAbs ≤ n := by
    rcases j with i|j
    · change (if c = i then (1:ℤ) else 0).natAbs ≤ n
      split <;> simp
      omega
    exact (eq j c).2
  have bounds := steps.state.bits
    (by rintro (i|j); exact .inl rfl; exact .inr rfl)
    (Q:=Q) (by rintro (i|j); exact over_zero _; exact given j j.property)
    cap dim word old
  refine ⟨b,_,act,bounds.1,dvd_mul_right _ _,?_⟩
  intro j hj
  rw [show b j = x (.inr ⟨j,hj⟩) from (restrict ⟨j,hj⟩).trans (out _)]
  obtain ⟨k,hk,_⟩ := bounds.2 (.inr ⟨j,hj⟩)
  exact ⟨k,hk⟩

end ModularGame.Blend.Pivot
