import ModularGame.Template.Selection

/-!
# Sampling a target visit

The mass of a core is its number of positive-time visits. The
identity below proves that this is exactly the law obtained by
sampling a template, time and target and tracing backwards.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {J : Type*}

def bucket (A : Finset J) (c : J → ℕ) (i : ℕ) :=
  A.filter fun a => Nat.log 2 (c a) = i

theorem dyadic {A : Finset J} {c : J → ℕ} {a : J} {i : ℕ}
    (pos : ∀ a ∈ A, 0 < c a) (mem : a ∈ bucket A c i) :
    2^i ≤ c a ∧ c a < 2*(2^i) := by
  obtain ⟨hit,eq⟩ := mem_filter.mp mem
  rw [← eq,← pow_succ']
  exact ⟨Nat.pow_log_le_self _ (pos _ hit).ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem popular {A : Finset J} {c : J → ℕ} {w : ℕ} (wp : 0 < w)
    (bound : ∀ a ∈ A, c a < 2^w) :
    ∃ i < w, ∑ a ∈ A, c a ≤ w * ∑ a ∈ bucket A c i, c a := by
  let f (i : ℕ) := ∑ a ∈ bucket A c i, c a
  have inside (a : J) (ha : a ∈ A) : Nat.log 2 (c a) ∈ range w := by
    apply mem_range.mpr
    by_cases zero : c a = 0
    · simpa [zero]
    by_contra! h
    exact (bound _ ha).not_ge ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.pow_log_le_self _ zero))
  have mass : ∑ i ∈ range w, f i = ∑ a ∈ A, c a := by
    rw [show (∑ i ∈ range w, f i) = _ from
      sum_fiberwise_eq_sum_filter A (range w) (fun a => Nat.log 2 (c a)) c,
      filter_true_of_mem inside]
  obtain ⟨i,hi,top⟩ := exists_max_image (range w) f (nonempty_range_iff.mpr wp.ne')
  exact ⟨i,mem_range.mp hi,by rw [← mass]; simpa [f] using sum_le_card_nsmul _ _ _ top⟩

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {σ : Equiv.Perm G} {D : ℕ} {B X R : Finset G}
  {x : I → ℕ → G}

abbrev Sample (I G : Type*) := Rec I G × G

def coins (A : Finset (Core I G)) (X R : Finset G) := (A ×ˢ X) ×ˢ R

def mult (c : Core I G → ℕ) (z : Sample I G) := c z.1.1

def sumWeight (c : Core I G → ℕ) (P : Finset (Sample I G)) := ∑ z ∈ P, mult c z

omit [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I] [Fintype I] in
theorem coin_mass (c : Core I G → ℕ) (A : Finset (Core I G)) (X R : Finset G) :
    sumWeight c (coins A X R) = (∑ a ∈ A, c a)*X.card*R.card := by
  simp only [sumWeight,coins,mult,sum_product,sum_const,smul_eq_mul,← mul_sum]
  ring

omit [DecidableEq I] in
theorem visit_law (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (B : Finset G)
    (f : Core I G → ℕ) :
    (∑ i, ∑ j ∈ range D, ∑ v ∈ B, f (i,origin σ (x i) D j v)) =
    ∑ a, visits σ x D B a * f a := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [visits,weight,sum_mul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro j _
  let u := advance σ (x i) D (j+1)
  let t (s : G) := visit B (path σ x D (i,s)) j * f (i,s)
  change _ = ∑ s, t s
  rw [← u.symm.sum_comp t]
  have line (v : G) : t (u.symm v) =
      if v ∈ B then f (i,origin σ (x i) D j v) else 0 := by
    change (if u (u.symm v) ∈ B then 1 else 0) * _ = _
    rw [u.apply_symm_apply]
    by_cases hv : v ∈ B <;> simp [hv,u,origin]
  simp only [line,sum_ite_mem,univ_inter]

omit [DecidableEq I] in
theorem draw_law (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (B X R : Finset G)
    (f : Sample I G → ℕ) :
    (∑ i, ∑ j ∈ range D, ∑ v ∈ B, ∑ y ∈ X, ∑ z ∈ R,
      f (((i,origin σ (x i) D j v),y),z)) =
    ∑ z ∈ coins univ X R, mult (visits σ x D B) z * f z := by
  rw [visit_law σ x D B (fun a => ∑ y ∈ X, ∑ z ∈ R, f ((a,y),z))]
  simp only [coins,sum_product,mult,mul_sum]

omit [DecidableEq G] [AddCommGroup G] [DecidableEq I] in
theorem coin_sub {A : Finset (Core I G)} {P : Finset (Sample I G)}
    (sub : P ⊆ coins A X R) : P ⊆ coins univ X R :=
  sub.trans (product_subset_product (product_subset_product (subset_univ A) (Subset.refl _))
    (Subset.refl _))

omit [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I] [Fintype I] in
theorem pickup {A : Finset (Core I G)} {P : Finset (Sample I G)}
    {c : Core I G → ℕ} {H : ℕ} (le : ∀ a ∈ A, H ≤ c a)
    (sub : P ⊆ coins A X R) : P.card * H ≤ sumWeight c P := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun z hz => le z.1.1 (mem_product.mp (mem_product.mp (sub hz)).1).1

end ModularGame.Template
