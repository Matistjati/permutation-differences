import ModularGame.Template.Pressure
import ModularGame.Template.Incidence

/-!
# Common-shift guarantee for all proposals in one visit class

The parameter W bounds the losses in the mixing estimates and in
the ratios of the class and pool sizes. Self pairs are included.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template

def ratio (W P p : ℕ) := 7*W*P*p

theorem charges {n m f P p d W : ℕ}
    (wp : 0 < W) (dp : d ≤ p) (pm : p ≤ m) (mp : m ≤ W*p) :
    p*(2*W*P*m*f) + f*m*(P*m) + f*m*(P*p) +
    f*(d*(P*d)*W) + 2*(f*(d*(P*p)*W)) ≤ ratio W P p*(f*m) + n := by
  have lab := Nat.mul_le_mul_left (f*m*P) mp
  have pos := Nat.mul_le_mul_right (f*m*P*p) wp
  have core := Nat.mul_le_mul_left (f*P*W) (Nat.mul_le_mul dp (dp.trans pm))
  have before := Nat.mul_le_mul_left (f*P*p*W) (dp.trans pm)
  unfold ratio
  linarith only [lab,pos,core,before,Nat.zero_le n]

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {F : Finset (Rec I G)} {A : Finset (Core I G)}
  {X R : Finset G} {V : Core I G → Finset G} {W d : ℕ}

structure Prepared (R X : Finset G) (W : ℕ) : Prop where
  wp : 0 < W
  pos : X.Nonempty
  many : X.card ≤ R.card
  few : R.card ≤ W*X.card
  limit : Append.limit R X W
  flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖Endpoints.spectrum R χ‖^2 ≤
    (↑(W*R.card:ℕ):ℝ)

theorem conflict_bill (prep : Prepared R X W) (inside : F ⊆ A ×ˢ X)
    (small : d ≤ X.card) (size : ∀ a ∈ A, (V a).card ≤ d)
    (through : Through A V d)
    (cap : ∀ i, (byIndex A i).card * R.card ≤ W*Fintype.card I*Fintype.card G)
    (σ : Equiv.Perm G) :
    ∑ h, tally (pressure σ V) (onAxis F (start σ) R h) ≤
      ratio W (Fintype.card I) X.card*(F.card*R.card) := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    have zero : F = ∅ := eq_empty_of_forall_notMem fun a _ => isEmptyElim a.1.1
    simp [zero,onAxis,tally]
  | inr nonempty =>
    let P := Fintype.card I
    let m := R.card
    let p := X.card
    let E := onAxis F (start σ) R
    have tmp : ∑ h, bill sameTemplate (E h) ≤ p*(2*W*P*m*F.card) := by
      apply template_bill inside prep.flat
      intro i
      have le := Nat.mul_le_mul_right R.card (cap i)
      have pos := Nat.mul_le_mul_right (W*R.card*Fintype.card G) (Fintype.card_pos (α:=I))
      unfold P m
      linarith only [le,pos]
    have lab : ∑ h, bill sameLabel (E h) ≤ F.card*m*(P*m) := by
      apply (sum_le_sum (s:=univ) (fun h _ => label_bill F σ R h)).trans
      rw [← sum_mul,onAxis_mass]
    have init : ∑ h, bill (sameStart σ) (E h) ≤ F.card*m*(P*p) := by
      have each (h : G) : bill (sameStart σ) (E h) ≤ (E h).card*(P*p) :=
        start_bill ((filter_subset _ _).trans inside) σ
      apply (sum_le_sum (s:=univ) (fun h _ => each h)).trans
      unfold E
      rw [← sum_mul,onAxis_mass]
    have core := share_bill inside size through prep.limit σ
    have early := before_bill inside size prep.limit prep.pos σ
    simp only [tally,pressure_total,sum_add_distrib]
    apply (Nat.add_le_add tmp (Nat.add_le_add lab (Nat.add_le_add init
      (Nat.add_le_add core (Nat.add_le_add early early))))).trans
    simpa only [two_mul,add_zero,add_assoc] using
      charges (n:=0) (f:=F.card) (P:=P) prep.wp small prep.many prep.few

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem axis_fiber (F : Finset (Rec I G)) (σ : Equiv.Perm G) (R : Finset G) (h : G) :
    ((F ×ˢ R).filter (fun a => start σ a.1 + a.2 = h)).card =
      (onAxis F (start σ) R h).card := by
  rw [card_filter,sum_product,onAxis,card_filter]
  apply sum_congr rfl
  intro a _
  simp only [show ∀ z, start σ a + z = h ↔ z = h-start σ a
    from fun z => by rw [eq_sub_iff_add_eq,add_comm z]]
  rw [sum_ite_eq' R (h-start σ a) (fun _ => 1)]

omit [Fintype I] [DecidableEq I] in
theorem axis_draws {r : ℕ} (σ : Equiv.Perm G) (rp : 0 < r)
    (cost : ∑ h, tally (pressure σ V) (onAxis F (start σ) R h) ≤ r*(F.card*R.card)) :
    F.card*R.card ≤ 2*((F ×ˢ R).filter
      (fun a => start σ a.1 + a.2 ∈ axes (pressure σ V) F (start σ) R r)).card := by
  have eq := sum_fiberwise_eq_sum_filter (F ×ˢ R) (axes (pressure σ V) F (start σ) R r)
    (fun a => start σ a.1 + a.2) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,axis_fiber] at eq
  rw [← eq]
  exact axis_weight rp cost

omit [Fintype I] [DecidableEq I] in
theorem chosen_size {σ : Equiv.Perm G} {r : ℕ} {h : G} {S : Finset (Rec I G)}
    (good : h ∈ axes (pressure σ V) F (start σ) R r)
    (scan : Scan (conflict σ V) (pressure σ V) (onAxis F (start σ) R h) r S) (rp : 0 < r) :
    F.card*R.card ≤ 64*Fintype.card G*r*S.card := by
  obtain ⟨enough,cheap⟩ := (mem_filter.mp good).2
  exact enough.trans ((Nat.mul_le_mul_left _ (scan.size (pressure_dom σ V _) rp cheap)).trans (le_of_eq (by ring)))

end ModularGame.Template

