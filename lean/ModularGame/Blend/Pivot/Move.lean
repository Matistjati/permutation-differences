import ModularGame.Blend.Pivot.Motion

/-!
# Updating the basis

Changing coordinates along a null direction preserves the vector
of weighted sums. At a blocking index we exchange a basis column
for a fresh one. Otherwise the entering variable is frozen at one.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot
variable {I J : Type*} [DecidableEq J] {b : I → J} {e : J}
  {d : I → ℚ} {x h : J → ℚ} {t : ℚ}

theorem changed_box (inj : Function.Injective b) (fresh : e ∉ Set.range b)
    (box : ∀ j, 0 ≤ x j ∧ x j ≤ h j) (one : h e = 1)
    (move : Meets (h ∘ b) (x ∘ b) d (x e) t) (j : J) :
    0 ≤ change b e x d t j ∧ change b e x d t j ≤ h j := by
  by_cases eq : j = e
  · rw [eq,input fresh,one]
    exact move.2.1
  by_cases hit : j ∈ Set.range b
  · obtain ⟨i,rfl⟩ := hit
    rw [basic inj fresh]
    exact move.2.2.1 i
  rw [fixed eq hit]
  exact box j

omit [DecidableEq J] in
theorem exchange [DecidableEq I] (inj : Function.Injective b) (fresh : e ∉ Set.range b) (i : I) :
    Function.Injective (Function.update b i e) := by
  intro a k eq
  by_cases ai : a = i
  · subst a
    by_cases ki : k = i
    · exact ki.symm
    rw [Function.update_self,Function.update_of_ne ki] at eq
    exact (fresh ⟨k,eq.symm⟩).elim
  rw [Function.update_of_ne ai] at eq
  by_cases ki : k = i
  · subst k
    rw [Function.update_self] at eq
    exact (fresh ⟨a,eq⟩).elim
  rw [Function.update_of_ne ki] at eq
  exact inj eq

def square (P : Matrix I J ℤ) (b : I → J) : Matrix I I ℤ :=
  Matrix.of (fun a i => P a (b i))

omit [DecidableEq J] in
theorem replace [DecidableEq I] (P : Matrix I J ℤ) (b : I → J) (e : J) (i : I) :
    square P (Function.update b i e) = (square P b).updateCol i (fun a => P a e) := by
  ext a k
  by_cases eq : k = i
  · subst k
    simp [square]
  simp [square,Function.update_of_ne eq,Matrix.updateCol_ne eq]

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem on_basis (inj : Function.Injective b) (y : J → ℚ) (v : J → ℚ) :
    ∑ j ∈ univ.image b, y j*v j = ∑ i, y (b i)*v (b i) :=
  sum_image inj.injOn

theorem extended (inj : Function.Injective b) (d : I → ℚ) (v : J → ℚ) :
    ∑ j, Function.extend b d 0 j*v j = ∑ i, d i*v (b i) := by
  rw [← sum_subset (subset_univ (univ.image b)) (f:=fun j => Function.extend b d 0 j*v j) (by
    intro j _ out
    rw [Function.extend_apply' _ _ _ (by simpa using out)]
    simp),on_basis inj]
  simp_rw [inj.extend_apply]

theorem conserved (inj : Function.Injective b) (v : J → ℚ)
    (link : ∑ i, v (b i)*d i = -v e) :
    ∑ j, change b e x d t j*v j = ∑ j, x j*v j := by
  simp only [change,add_mul,mul_assoc,sum_add_distrib,← mul_sum,extended inj]
  simp_rw [mul_comm (d _) (v _)]
  rw [link]
  simp

omit [Fintype J] in
/-- After an exchange a nonbasic column was either already outside
the basis, or was the column hitting its bound. -/
theorem leaving [DecidableEq I] {i : I} (inj : Function.Injective b)
    (fresh : e ∉ Set.range b) (endpt : x (b i)+t*d i = 0 ∨ x (b i)+t*d i = h (b i))
    {j : J} (out : j ∉ Set.range (Function.update b i e)) :
    let y := change b e x d t
    (j ≠ e ∧ j ∉ Set.range b ∧ y j = x j) ∨ (y j = 0 ∨ y j = h j) := by
  intro y
  have ne : j ≠ e := fun eq => out ⟨i,(Function.update_self _ _ _).trans eq.symm⟩
  by_cases hit : j ∈ Set.range b
  · obtain ⟨k,rfl⟩ := hit
    have eq : k = i := by
      by_contra nk
      exact out ⟨k,Function.update_of_ne nk _ _⟩
    subst k
    unfold y
    rw [basic inj fresh]
    exact Or.inr endpt
  exact Or.inl ⟨ne,hit,fixed ne hit⟩

end ModularGame.Blend.Pivot
