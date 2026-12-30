import ModularGame.Template.Crossings

/-!
# The cost of collisions of template identifiers

Use Cauchy--Schwarz over the first label, then the existing
unweighted Fourier estimate for a single template and first label.
Summing the fiber cardinalities recovers the exact record count.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template

variable {I J G : Type*} [DecidableEq G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {F : Finset (Rec I G)} {A : Finset (Core I G)}
  {X R : Finset G} {σ : Equiv.Perm G} {B k : ℕ}

def rows (F : Finset (Rec I G)) (i : I) := F.filter fun a => a.1.1=i
def cells (F : Finset (Rec I G)) (i : I) (x : G) := (rows F i).filter fun a => a.2=x
def byIndex (A : Finset (Core I G)) (i : I) := A.filter fun a => a.1=i

omit [AddCommGroup G] [Fintype I] [DecidableEq G] in
theorem rows_mem {a : Rec I G} {i : I} :
    a ∈ rows F i ↔ a ∈ F ∧ a.1.1=i := mem_filter

omit [AddCommGroup G] [DecidableEq G] in
theorem template_identity (F : Finset (Rec I G)) :
    bill sameTemplate F = ∑ i, (rows F i).card^2 := by
  have eq (a : Rec I G) : adjacent sameTemplate F a = rows F a.1.1 := by
    ext b
    rw [mem_adjacent,rows_mem,sameTemplate,eq_comm (a:=a.1.1)]
  simp only [bill,eq]
  rw [← sum_fiberwise F (fun a => a.1.1)]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (g:=fun _ => (rows F i).card)
    (fun a ha => by rw [(mem_filter.mp ha).2]),sum_const,smul_eq_mul,sq]
  rfl

omit [AddCommGroup G] [Fintype I] in
theorem split_cells (inside : ∀ a ∈ F, a.2 ∈ X) (i : I) :
    ∑ x ∈ X, (cells F i x).card = (rows F i).card := by
  unfold cells
  rw [sum_card_fiberwise_eq_card_filter (rows F i) X Prod.snd]
  rw [filter_true_of_mem]
  exact fun a ha => inside a (rows_mem.mp ha).1

omit [AddCommGroup G] in
theorem cell_total (inside : ∀ a ∈ F, a.2 ∈ X) :
    ∑ i, ∑ x ∈ X, (cells F i x).card = F.card := by
  simp only [split_cells inside]
  unfold rows
  rw [sum_card_fiberwise_eq_card_filter F univ (fun a => a.1.1)]
  simp

omit [Fintype I] in
theorem cell_inj (F : Finset (Rec I G)) (σ : Equiv.Perm G) (i : I) (x : G) :
    Set.InjOn (start σ) (↑(cells F i x) : Set (Rec I G)) := by
  intro a ha b hb eq
  obtain ⟨ai,ax⟩ := mem_filter.mp ha
  obtain ⟨bi,bx⟩ := mem_filter.mp hb
  exact record_unique ((rows_mem.mp ai).2.trans (rows_mem.mp bi).2.symm)
    (ax.trans bx.symm) eq

omit [AddCommGroup G] [Fintype I] in
theorem cell_cap (inside : F ⊆ A ×ˢ X) (i : I) (x : G) :
    (cells F i x).card ≤ (byIndex A i).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    obtain ⟨mem,eq⟩ := rows_mem.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨(mem_product.mp (inside mem)).1,eq⟩
  intro a ha b hb eq
  exact Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

omit [Fintype I] in
theorem shifted_cell (F : Finset (Rec I G)) (σ : Equiv.Perm G)
    (R : Finset G) (i : I) (x h : G) :
    (cells (onAxis F (start σ) R h) i x).card =
      (Endpoints.eligible ((cells F i x).image (start σ)) R h).card := by
  have eq : cells (onAxis F (start σ) R h) i x =
      (cells F i x).filter (fun a => h-start σ a ∈ R) := by
    ext a
    simp [cells,rows,onAxis,and_assoc,and_left_comm,and_comm]
  rw [eq,← card_image_of_injOn ((cell_inj F σ i x).mono
    (show (↑((cells F i x).filter (fun a => h-start σ a ∈ R)) :
      Set (Rec I G)) ⊆ ↑(cells F i x) from filter_subset _ _))]
  congr 1
  ext v
  simp only [mem_image,mem_filter,Endpoints.mem_eligible]
  grind

variable [Fintype G]

theorem template_bill (inside : F ⊆ A ×ˢ X)
    (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖Endpoints.spectrum R χ‖^2 ≤ B)
    (cap : ∀ i, (byIndex A i).card*R.card^2 + B*Fintype.card G ≤ Fintype.card G*k)
    (σ : Equiv.Perm G) :
    ∑ h, bill sameTemplate (onAxis F (start σ) R h) ≤ X.card*(k*F.card) := by
  have one (h : G) :
      bill sameTemplate (onAxis F (start σ) R h) ≤
        X.card*∑ i, ∑ x ∈ X, (cells (onAxis F (start σ) R h) i x).card^2 := by
    rw [template_identity,mul_sum]
    apply sum_le_sum
    intro i _
    let T := onAxis F (start σ) R h
    have mem : ∀ a ∈ T, a.2 ∈ X :=
      fun _ ha => (mem_product.mp (inside (mem_filter.mp ha).1)).2
    have sq := sum_mul_sq_le_sq_mul_sq X (fun _ => 1) (fun x => (cells T i x).card)
    simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,split_cells mem] using sq
  have each (i : I) (x : G) :
      (∑ h, (cells (onAxis F (start σ) R h) i x).card^2) ≤ k*(cells F i x).card := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=G))
    simp only [shifted_cell]
    apply (Endpoints.second_moment flat (Subset.refl R) _).trans
    rw [card_image_of_injOn (cell_inj F σ i x)]
    have base := (Nat.add_le_add_right (Nat.mul_le_mul_right (R.card^2)
      (cell_cap inside i x)) (B*Fintype.card G)).trans (cap i)
    linarith only [Nat.mul_le_mul_right (cells F i x).card base]
  apply (sum_le_sum (fun h _ => one h)).trans
  rw [← mul_sum,sum_comm]
  apply Nat.mul_le_mul_left
  rw [← cell_total (F:=F) (X:=X) (fun _ ha => (mem_product.mp (inside ha)).2),mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun x _ => each i x

end ModularGame.Template
