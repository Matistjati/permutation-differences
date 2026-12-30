import ModularGame.Long.ListSeries

/-!
# Charging actual visits to the sampled list records
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {J R G : Type*} [Fintype R]

theorem charge_count {J R : Type*} [Fintype R] (T : Finset J)
    {f : J → R} (inj : Function.Injective f) {g : R → ℝ}
    (nn : ∀ i, 0 ≤ g i) (hit : ∀ i ∈ T, 1 ≤ g (f i)) :
    (T.card:ℝ) ≤ ∑ i, g i := by
  rw [← show (∑ _i ∈ T, (1:ℝ)) = T.card by simp]
  exact sum_le_sum_of_injOn f inj.injOn (subset_univ _) hit (fun i _ _ => nn i)

variable [Fintype G] [DecidableEq G] [Fintype J]

theorem shifted_pre (u : J → G) (σ : Equiv.Perm G) {r : G → ℝ}
    (le : ∀ w, (Append.load u w:ℝ) ≤ r (σ w)) :
    quad (fun w => (Append.load u w:ℝ)) ≤ energy r := by
  rw [quad_sum]
  apply le_trans _ (Equiv.sum_comp σ (fun v => (r v)^2)).le
  exact sum_le_sum (fun w _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (le w) 2)

namespace ListWalk
variable {α β I : Type*} [AddCommGroup G]
  {σ : Equiv.Perm G} {h : G} {U W : Finset G} {Q j r ℓ : ℕ}
  {l : β → ℕ → G} {y : α → G} {z : BatchDraws α β U Q j r}

def late (σ : Equiv.Perm G) (y : α → G) (l : β → ℕ → G) (h : G)
    (z : BatchDraws α β U Q j r) (i : Kept W σ y l h z) :=
  suffix σ (endpoint σ y (h-i.val.1.val) j (packets z i.val)) (l (z i.val).1) r

omit [Fintype G] in
theorem late_count (σ : Equiv.Perm G) (y : α → G) (l : β → ℕ → G) (h : G)
    (z : BatchDraws α β U Q j r) (w : G) :
    ((crowd (late (W:=W) σ y l h z) w).card:ℝ) ≤
      weights (sample U Q (allVisits W σ y l j r) h) z w := by
  have inj := Subtype.val_injective (p:=fun i => i ∈ retained W σ y l h z)
  unfold weights
  refine charge_count _ inj ?_ ?_
  · intro i
    unfold sample allVisits record
    exact sum_nonneg fun _ _ => flag_nn _
  intro i hi
  obtain ⟨k,_,eq⟩ := mem_image.mp (mem_filter.mp hi).2
  have live := (mem_filter.mp i.property).2
  exact (flag_of ⟨live,eq⟩).symm.le.trans (single_le_sum (f:=fun a =>
    record W σ y j r (h-i.val.1.val) (l (z i.val).1) a (packets z i.val) w)
    (fun _ _ => flag_nn _) (mem_univ k))

variable [DecidableEq I] {x : I → G} {X : Finset I}
  {B : β → Finset I} {g : β → ℕ → I}

theorem bundle_volume (W : Finset G) (σ : Equiv.Perm G) (x : I → G) (B : β → Finset I)
    (g : β → ℕ → I) (h : G) (z : BatchDraws ↥X β U Q j r) (ℓ : ℕ) :
    (volume (bundle W σ x B g h z ℓ).seen:ℝ) ≤ 2*(
      energy (weights (sample U Q (touch σ (values x X) j) h) (packets z)) +
      energy (weights (sample U Q (allVisits W σ (values x X) (project x g) j r) h) z)) := by
  have inj := Subtype.val_injective
    (p:=fun i => i ∈ retained W σ (values x X) (project x g) h z)
  exact volume_bound (union_count (first_count _ _ _ _ inj) (late_count _ _ _ _ _))

theorem bundle_pre (W : Finset G) (σ : Equiv.Perm G) (x : I → G) (B : β → Finset I)
    (g : β → ℕ → I) (h : G) (z : BatchDraws ↥X β U Q j r) (ℓ : ℕ) :
    quad (fun w => (Append.load (bundle W σ x B g h z ℓ).base w:ℝ)) ≤
      energy (weights (sample U Q (terminal W σ (values x X) (project x g) j r) h) z) := by
  have inj := Subtype.val_injective
    (p:=fun i => i ∈ retained W σ (values x X) (project x g) h z)
  apply shifted_pre _ σ
  intro w
  unfold weights
  apply charge_count _ inj (fun _ => flag_nn _)
  intro i hi
  have eq := (mem_filter.mp hi).2
  have live := (mem_filter.mp i.property).2
  exact (flag_of ⟨live,σ.symm_apply_eq.mp eq⟩).symm.le

end ListWalk
end ModularGame.Long
