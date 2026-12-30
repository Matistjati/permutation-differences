import ModularGame.Reserve.Kit
import ModularGame.Reserve.Correct
import ModularGame.Long.FlowRun
import ModularGame.Long.ListRun
import ModularGame.Long.ShortRun

/-!
# The reserve after temporary substitution

Embedding every reserved index as a left summand keeps the original
occurrence available for later use. The matching obtained by early
placement instead uses the right summand at every substituted index.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Long Samples

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {n T w Λ L M F j : ℕ} {S : Finset G} {x y : I → G} {U X Z V A : Finset I}
  {k : Kit I} {Q : Matching I G}

def left (U : Finset I) : Finset (I ⊕ I) := U.image Sum.inl

theorem left_sub (h : X ⊆ U) : left X ⊆ left U := image_mono _ h

theorem left_join (X Z : Finset I) : left X ∪ left Z = left (X ∪ Z) := (image_union _ _).symm

theorem left_card (X : Finset I) : (left X).card = X.card := card_image_of_injective _ Sum.inl_injective

theorem left_clear (h : Disjoint X Z) : Disjoint (left X) (left Z) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨i',hi',eq⟩ := mem_image.mp hb
  exact disjoint_left.mp h hi (Sum.inl.inj eq ▸ hi')

omit [DecidableEq G] [AddCommGroup G] [Fintype G] in
theorem left_distinct (h : Set.InjOn x ↑X) (y : I → G) :
    Set.InjOn (Sum.elim x y) ↑(left X) := by
  intro u hu v hv eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact congrArg Sum.inl (h hi hj eq)

omit [AddCommGroup G] [Fintype G] in
theorem left_freq (X : Finset I) (x y : I → G) (g : G) :
    freq (left X) (Sum.elim x y) g = freq X x g := by
  unfold freq
  have eq : (left X).filter (fun i => Sum.elim x y i = g) =
      left (X.filter (fun i => x i = g)) := by
    ext i
    cases i <;> simp [left]
  rw [eq,left_card]

def Kit.depot (k : Kit I) (U X : Finset I) : Depot (I ⊕ I) where
  domain := U.disjSum (k.mark X)
  X := left X
  Z := left k.last
  kind := k.kind
  blocks := left ∘ k.blocks

theorem in_domain (h : X ⊆ U) : left X ⊆ U.disjSum A := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact inl_mem_disjSum.mpr (h hu)

namespace Packed
variable (p : Packed x U S n M F L w Λ k)
include p

theorem stocked (sample : X ⊆ k.pop) (size : X.card = poolSize F L w) (y : I → G) :
    Stocked (k.depot U X) (Sum.elim x y) F L w Λ := by
  have sub := union_subset_union sample (Subset.refl k.last)
  refine ⟨in_domain (sample.trans p.pop),in_domain p.last,
    fun j hj => in_domain ((p.inside j hj).trans p.store),left_clear (p.clean.mono_left sample),
    ?_,fun i hi j hj ne => left_clear (p.apart i hi j hj ne),?_,(left_card X).trans size⟩
  · intro j hj
    change Disjoint (left X ∪ left k.last) (left (k.blocks j))
    rw [left_join]
    exact left_clear (p.clear.symm.mono sub (p.inside j hj))
  · change Set.InjOn (Sum.elim x y) (↑(left X ∪ left k.last) : Set (I ⊕ I))
    rw [left_join]
    exact left_distinct (p.distinct.mono (by exact sub :
      ↑(X ∪ k.last) ⊆ (↑(k.pop ∪ k.last) : Set I))) y

theorem first_open {R : Matching (I ⊕ I) G}
    (ok : R.Valid (Sum.elim x y)) (count : R.holes.card = startHoles F L)
    (sub : R.used ⊆ U.disjSum (k.mark X)) (free : Disjoint R.used (left (k.mark X))) :
    Open (k.depot U X) (Sum.elim x y) F L w Λ (initial (k.depot U X) R) (blockCount L Λ) := by
  apply initial_open ok sub count
  · change Disjoint R.used (left X ∪ left k.last)
    rw [left_join]
    apply free.mono_right
    apply left_sub
    exact union_subset_union subset_union_right (Subset.refl _)
  · intro j hj
    exact free.mono_right (left_sub ((p.inside _ hj).trans
      (subset_union_left.trans subset_union_left)))

end Packed

variable {a : Depot I} {s : Phase I G}

theorem Open.large (u : Open a x F L w Λ s j) (stock : Stocked a x F L w Λ)
    (size : Size n T w Λ L M F) :
    9*a.X.card ≤ 10*s.X.card ∧ s.Q.holes.card ≤ s.X.card ∧ s.X.card ≤ poolSize F L w := by
  have := u.left
  have := stock.size
  have := size.toll_le (m:=s.Q.holes.card)
  have := size.slack
  have := u.ceiling
  have := card_le_card u.first
  omega

theorem Open.sizes (u : Open a x F L w Λ s j) (stock : Stocked a x F L w Λ)
    (h : Stage (Fintype.card G) T w Λ L M F s.Q.holes.card) (count : a.Z.card = poolSize F L w) :
    Long.Sizes s.Q x s.X s.Z (seed (Fintype.card G) F) w L Λ := by
  have eq : (s.Z.image x).card = s.Z.card := card_image_iff.mpr (stock.inj.mono
    (by exact u.last.trans subset_union_right : ↑s.Z ⊆ (↑(a.X ∪ a.Z) : Set I)))
  obtain ⟨_,first,last⟩ := u.large stock h.toSize
  have := u.right
  have := card_le_card u.last
  have := u.ceiling
  have := h.slack
  exact h.window first last (by omega) (by omega)

theorem Size.sample_floor (h : Size n T w Λ L M F) :
    32768*w ≤ poolSize F L w := by
  have low : 32768 ≤ w^4 := (show 32768 ≤ w^2 by have := Nat.pow_le_pow_left h.wp 2; omega).trans
    (Nat.pow_le_pow_right h.wp' (by decide))
  have p : 0 < startHoles F L := by
    have := h.lp
    have := Size.initial_floor (L:=L) (F:=F)
    omega
  unfold poolSize
  rw [pow_succ]
  exact (Nat.mul_le_mul_right w low).trans (Nat.le_mul_of_pos_left _ p)

end ModularGame.Reserve
