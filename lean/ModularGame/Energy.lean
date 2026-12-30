import ModularGame.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Additive and mixed energies

The counts retain multiplicities by working on a set of indices X.
All functions here have natural-number values. The pure energy includes
ordered pairs and the diagonal, including when G has 2-torsion.
-/
open Finset
noncomputable section
namespace ModularGame

variable {I G : Type*} [DecidableEq G]

def freq (X : Finset I) (x : I → G) (v : G) := (X.filter (fun i => x i = v)).card

theorem freq_sum [Fintype G] (X : Finset I) (x : I → G) :
    ∑ v, freq X x v = X.card :=
  (card_eq_sum_card_fiberwise (s := X) (t := univ) (f := x) (fun _ _ => mem_univ _)).symm

theorem freq_weight [Fintype G] (X : Finset I) (x : I → G) (F : G → ℕ) :
    ∑ v, freq X x v * F v = ∑ i ∈ X, F (x i) := by
  simpa only [sum_const, smul_eq_mul, freq] using
    sum_fiberwise_of_maps_to' (s := X) (t := univ) (g := x) (fun _ _ => mem_univ _) F

theorem freq_mono {A X : Finset I} (sub : A ⊆ X) (x : I → G) (v : G) :
    freq A x v ≤ freq X x v :=
  card_le_card (filter_subset_filter _ sub)

theorem freq_sq [Fintype G] {X : Finset I} {x : I → G} {b : ℕ}
    (cap : ∀ v, freq X x v ≤ b) : ∑ v, (freq X x v)^2 ≤ b * X.card := by
  calc
    _ ≤ ∑ v, b * freq X x v := sum_le_sum fun v _ => by
      rw [sq]
      exact Nat.mul_le_mul_right _ (cap v)
    _ = _ := by rw [← mul_sum, freq_sum]

namespace Energy
variable [AddCommGroup G]
  {P : Finset G} {X : Finset I} {x : I → G} {v : G}

def mark (P : Finset G) (z : G) : ℕ := if z ∈ P then 1 else 0

def Q (P : Finset G) (z : G) := ∑ a ∈ P, mark P (z-a)

def D (P : Finset G) (X : Finset I) (x : I → G) (z : G) := ∑ a ∈ P, freq X x (z-a)

def U (P : Finset G) (v : G) := ∑ a ∈ P, Q P (v+a)

def V (P : Finset G) (X : Finset I) (x : I → G) (v : G) := ∑ i ∈ X, D P X x (v+x i)

def phi (m : ℕ) (P : Finset G) (X : Finset I) (x : I → G) (v : G) :=
  X.card * U P v + m * V P X x v

theorem Q_le (P : Finset G) (z : G) : Q P z ≤ P.card := by
  unfold Q mark
  simpa only [smul_eq_mul, mul_one] using sum_le_card_nsmul P
    (fun a => if z-a ∈ P then 1 else (0 : ℕ)) 1 (by intro a _; split <;> omega)

theorem Q_eq (P : Finset G) (z : G) :
    Q P z = freq (P ×ˢ P) (fun p => p.1 + p.2) z := by
  rw [freq, card_filter, sum_product, Q]
  apply sum_congr rfl
  intro a _
  simp only [show ∀ b : G, a + b = z ↔ b = z - a from
    fun b => by rw [eq_sub_iff_add_eq, add_comm b]]
  rw [sum_ite_eq' P (z-a) (fun _ => 1)]
  rfl

theorem D_eq (P : Finset G) (X : Finset I) (x : I → G) (z : G) :
    D P X x z = freq (P ×ˢ X) (fun p => p.1 + x p.2) z := by
  rw [freq, card_filter, sum_product, D]
  apply sum_congr rfl
  intro a _
  rw [freq, card_filter]
  simp only [show ∀ b : G, a + b = z ↔ b = z - a from
    fun b => by rw [eq_sub_iff_add_eq, add_comm b]]

theorem Q_insert (hv : v ∉ P) (z : G) :
    Q (insert v P) z = Q P z + 2 * mark P (z-v) + if z = v+v then 1 else 0 := by
  have aux (a : G) : mark (insert v P) (z-a) =
      mark P (z-a) + if a = z-v then 1 else 0 := by
    have e : z-a = v ↔ a = z-v := by rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm a, eq_comm]
    unfold mark
    by_cases h : a = z-v
    · simp [hv, h]
    · simp [e, h]
  rw [Q, sum_insert hv, aux, Q]
  simp only [aux, sum_add_distrib, sum_ite_eq']
  have he : v = z-v ↔ z = v+v := by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [he, mark]
  omega

theorem D_insert (hv : v ∉ P) (X : Finset I) (x : I → G) (z : G) :
    D (insert v P) X x z = D P X x z + freq X x (z-v) := by
  rw [D, sum_insert hv, D, add_comm]

theorem phi_mono (hv : v ∉ P) (m : ℕ) (X : Finset I) (x : I → G) (u : G) :
    phi m P X x u ≤ phi m (insert v P) X x u := by
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    rw [U, U, sum_insert hv]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact sum_le_sum fun a _ => by rw [Q_insert hv]; omega
  · apply Nat.mul_le_mul_left
    exact sum_le_sum fun i _ => by rw [D_insert hv]; omega

variable [Fintype G]

def pureEnergy (P : Finset G) := ∑ z, (Q P z)^2

def mixedEnergy (P : Finset G) (X : Finset I) (x : I → G) := ∑ z, (D P X x z)^2

theorem Q_sum (P : Finset G) : ∑ z, Q P z = P.card^2 := by
  simp only [Q_eq, freq_sum, card_product, sq]

theorem D_sum (P : Finset G) (X : Finset I) (x : I → G) :
    ∑ z, D P X x z = P.card * X.card := by
  simp only [D_eq, freq_sum, card_product]

theorem phi_sum (m : ℕ) (P : Finset G) (X : Finset I) (x : I → G) :
    ∑ v, phi m P X x v = X.card * P.card^3 + m * P.card * X.card^2 := by
  have u : ∑ v, U P v = P.card * P.card^2 := by
    unfold U
    rw [sum_comm]
    exact sum_const_nat fun a _ => (Equiv.sum_comp (Equiv.addRight a) (Q P)).trans (Q_sum P)
  have w : ∑ v, V P X x v = X.card * (P.card * X.card) := by
    unfold V
    rw [sum_comm]
    exact sum_const_nat fun i _ =>
      (Equiv.sum_comp (Equiv.addRight (x i)) (D P X x)).trans (D_sum P X x)
  unfold phi
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, u, w]
  ring

theorem mark_weight (P : Finset G) (v : G) (F : G → ℕ) :
    ∑ z, mark P (z-v) * F z = ∑ a ∈ P, F (v+a) := by
  rw [← Equiv.sum_comp (Equiv.addLeft v) (fun z => mark P (z-v) * F z)]
  simp [mark, ite_mul]

theorem shift_weight (X : Finset I) (x : I → G) (v : G) (F : G → ℕ) :
    ∑ z, freq X x (z-v) * F z = ∑ i ∈ X, F (v+x i) := by
  rw [← Equiv.sum_comp (Equiv.addLeft v) (fun z => freq X x (z-v) * F z)]
  simpa using freq_weight X x (fun u => F (v+u))

theorem pure_insert (hv : v ∉ P) :
    pureEnergy (insert v P) =
      pureEnergy P + 4 * U P v + 2 * Q P (v+v) + 4 * P.card + 1 := by
  have term (z : G) : (Q (insert v P) z)^2 = (Q P z)^2 +
      4 * (mark P (z-v) * Q P z) + 2 * (if z = v+v then Q P z else 0) +
      4 * mark P (z-v) + (if z = v+v then 1 else 0) := by
    rw [Q_insert hv]
    by_cases hz : z = v+v
    · subst z
      simp [mark, hv]
      ring
    · by_cases hm : z-v ∈ P <;> simp [mark, hm, hz]
      ring
  have cnt : ∑ z, mark P (z-v) = P.card := by
    simpa using mark_weight P v (fun _ => 1)
  simp only [pureEnergy, term, sum_add_distrib, ← mul_sum, mark_weight, cnt,
    sum_ite_eq', mem_univ, ite_true, U]

theorem mixed_insert (hv : v ∉ P) (X : Finset I) (x : I → G) :
    mixedEnergy (insert v P) X x =
      mixedEnergy P X x + 2 * V P X x v + ∑ z, (freq X x z)^2 := by
  have term (z : G) : (D (insert v P) X x z)^2 = (D P X x z)^2 +
      2 * (freq X x (z-v) * D P X x z) + (freq X x (z-v))^2 := by
    rw [D_insert hv]
    ring
  have eq : ∑ z, (freq X x (z-v))^2 = ∑ z, (freq X x z)^2 :=
    Equiv.sum_comp (Equiv.subRight v) (fun z => (freq X x z)^2)
  simp only [mixedEnergy, term, sum_add_distrib, ← mul_sum, shift_weight, eq, V]

/-- Difference tables sufficient to update candidate costs. -/
def differences (P : Finset G) (z : G) := ∑ a ∈ P, mark P (z+a)
def labelDiff (X : Finset I) (x : I → G) (z : G) := ∑ i ∈ X, freq X x (z+x i)

omit [Fintype G] in
theorem U_update (hv : v ∉ P) {u : G} (hu : u ∉ P) (ne : u ≠ v) :
    U (insert v P) u = U P u + 2 * differences P (u-v) + Q P (u+v) + mark P (v+v-u) := by
  rw [U, sum_insert hv, Q_insert hv]
  have first : mark P (u+v-v) = 0 := by simp [mark, hu]
  have second : u+v ≠ v+v := fun e => ne (add_right_cancel e)
  rw [first, ite_eq_right second]
  have other (a : G) : Q (insert v P) (u+a) =
      Q P (u+a) + 2 * mark P (u-v+a) + if a = v+v-u then 1 else 0 := by
    simp only [Q_insert hv, show u+a-v = u-v+a by abel,
      show u+a = v+v ↔ a = v+v-u by rw [eq_sub_iff_add_eq, add_comm a]]
  simp only [other, sum_add_distrib, ← mul_sum, sum_ite_eq', differences, U, mark]
  omega

omit [Fintype G] in
theorem V_update (hv : v ∉ P) (u : G) (X : Finset I) (x : I → G) :
    V (insert v P) X x u = V P X x u + labelDiff X x (u-v) := by
  rw [V, V, labelDiff, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [D_insert hv, show u+x i-v = u-v+x i by abel]

end Energy
end ModularGame
