import ModularGame.Energy

/-!
# Frequency identities for subset sums
-/
open Finset
noncomputable section
namespace ModularGame
variable {I J G : Type*} [DecidableEq G] [Fintype G]

/-- At most E/τ entries lie in fibers of a reference set with size above τ. -/
theorem rare_count {S T : Finset I} {f : I → G} {F : G → ℕ} (sub : S ⊆ T)
    (ref : ∀ z, F z = freq T f z) (τ : ℕ) :
    τ * (S.filter fun i => τ < F (f i)).card ≤ ∑ z, (F z)^2 := by
  calc
    _ ≤ ∑ i ∈ S.filter (fun i => τ < F (f i)), F (f i) := by
      rw [mul_comm, ← sum_const_nat (f := fun _ => τ) (fun _ _ => rfl)]
      exact sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ T, F (f i) := sum_le_sum_of_subset ((filter_subset _ _).trans sub)
    _ = _ := by
      rw [← freq_weight]
      exact sum_congr rfl fun z _ => by rw [← ref, sq]

omit [Fintype G] in
theorem freq_filtered (S : Finset I) (f : I → G) (p : G → Prop) [DecidablePred p] (z : G) :
    freq (S.filter (fun i => p (f i))) f z = if p z then freq S f z else 0 := by
  by_cases h : p z
  · rw [ite_eq_left h, freq, freq]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1, a.2.symm ▸ h⟩, a.2⟩⟩
  · rw [ite_eq_right h, freq, card_eq_zero]
    apply filter_eq_empty_iff.mpr
    intro i hi he
    exact h (he ▸ (mem_filter.mp hi).2)

variable [AddCommGroup G]

def conv (F H : G → ℕ) (z : G) := ∑ v, F v * H (z-v)

def key (f : I → G) (g : J → G) (t : I × J) := f t.1 + g t.2

theorem freq_product (A : Finset I) (B : Finset J) (f : I → G) (g : J → G) (z : G) :
    freq (A ×ˢ B) (key f g) z = conv (freq A f) (freq B g) z := by
  rw [conv, freq_weight A f (fun v => freq B g (z-v)), freq, card_filter, sum_product]
  apply sum_congr rfl
  intro i _
  rw [freq, card_filter]
  simp only [key, show ∀ v : G, f i + v = z ↔ v = z - f i from
    fun v => by rw [eq_sub_iff_add_eq, add_comm v]]

omit [Fintype G] in
theorem freq_swap (A : Finset I) (B : Finset J) (f : I → G) (g : J → G) (z : G) :
    freq (A ×ˢ B) (key f g) z = freq (B ×ˢ A) (key g f) z := by
  rw [freq, freq, card_filter, card_filter, sum_product, sum_product_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases h : g j + f i = z <;> simp [key, add_comm (f i), h]

omit [Fintype G] in
theorem freq_offDiag (A : Finset G) (z : G) :
    freq A.offDiag (key id id) z + freq A (fun a => a+a) z = Energy.Q A z := by
  rw [Energy.Q_eq, freq, freq, freq]
  let S := (A ×ˢ A).filter (fun a => a.1 + a.2 = z)
  have he : S.filter (fun a => a.1 ≠ a.2) = A.offDiag.filter (fun a => key id id a = z) := by
    ext a
    unfold S
    rw [mem_filter, mem_filter, mem_product, mem_filter, mem_offDiag]
    simp only [key, id_eq]
    tauto
  have hd : S.filter (fun a => ¬a.1 ≠ a.2) =
      (A.filter (fun a => a+a = z)).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp [S]
    aesop
  have hc := card_filter_add_card_filter_not (s := S) (fun a => a.1 ≠ a.2)
  rw [he, hd, card_image_iff.mpr (by intro a _ b _ e; exact congrArg Prod.fst e)] at hc
  exact hc

end ModularGame
