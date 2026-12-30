import ModularGame.Energy

/-!
# Choosing starts with low energy increase

The averaging argument first picks a reflection. For that fixed reflection,
it controls the total potential over the remaining candidate starts even as
their individual costs grow.
-/
open Finset
noncomputable section
namespace ModularGame.Energy

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {P A : Finset G} {X : Finset I} {x : I → G} {v : G} {m b j : ℕ}

structure Scale (m b : ℕ) (X : Finset I) (x : I → G) : Prop where
  pos : 0 < X.card
  small : X.card ≤ m
  pb : 0 < b
  ratio : m^2 ≤ Fintype.card G * b
  cap : ∀ z, freq X x z ≤ b

structure Controlled (m b : ℕ) (P : Finset G) (X : Finset I) (x : I → G) : Prop where
  pure : pureEnergy P ≤ 104 * b * m * P.card
  mixed : mixedEnergy P X x ≤ 49 * b * X.card * P.card

theorem controlled_empty (m b : ℕ) (X : Finset I) (x : I → G) :
    Controlled m b ∅ X x := by
  constructor <;> simp [pureEnergy, mixedEnergy, Q, D]

theorem Scale.mass (scale : Scale m b X x) (le : P.card ≤ m) :
    ∑ v, phi m P X x v ≤ 2 * X.card * m^3 := by
  rw [phi_sum]
  calc
    _ ≤ X.card * m^3 + m * m * (m * X.card) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) (by
          rw [sq]; exact Nat.mul_le_mul_right _ scale.small))
    _ = _ := by ring

/-- Average over the reflection parameter by translating the unused destinations. -/
theorem sum_starts (M : Matching I G) (x : I → G) (F : G → ℕ) :
    ∑ h, ∑ v ∈ M.starts x h, F v = (M.vacant x).card * ∑ v, F v := by
  have one (h : G) : ∑ v ∈ M.starts x h, F v = ∑ r ∈ M.vacant x, F (h-r) := by
    rw [Matching.starts_eq, sum_image]
    intro a _ b _ he
    exact sub_right_inj.mp he
  simp only [one]
  rw [sum_comm]
  exact sum_const_nat fun r _ => Equiv.sum_comp (Equiv.subRight r) F

theorem Scale.start_bound (scale : Scale m b X x) {M : Matching I G} (ok : M.Valid x)
    (holes : M.holes.card ≤ m) (small : P.card ≤ m) :
    ∃ h, ∑ v ∈ M.starts x h, phi m P X x v ≤ 2*b*X.card*m^2 := by
  have h : ∑ h, ∑ v ∈ M.starts x h, phi m P X x v ≤
      ∑ _h : G, 2*b*X.card*m^2 := by
    rw [sum_starts, ok.card_vacant, sum_const_nat (fun _ _ => rfl), card_univ]
    calc
      _ ≤ m * (2 * X.card * m^3) := Nat.mul_le_mul holes (scale.mass small)
      _ = 2 * X.card * m^2 * m^2 := by ring
      _ ≤ 2 * X.card * m^2 * (Fintype.card G * b) := Nat.mul_le_mul_left _ scale.ratio
      _ = _ := by ring
  obtain ⟨h, _, le⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨h, le⟩

private theorem cube_delta {p m : ℕ} (lt : p < m) :
    (p+1)^3 ≤ p^3 + 3*m^2 := by
  have h := Nat.pow_le_pow_left (show p+1 ≤ m from lt) 2
  nlinarith

theorem Scale.mass_step (scale : Scale m b X x) (lt : P.card < m) (hv : v ∉ P) :
    ∑ z, phi m (insert v P) X x z ≤ (∑ z, phi m P X x z) + 4*X.card*m^2 := by
  rw [phi_sum, phi_sum, card_insert_of_notMem hv]
  have h : X.card^2 ≤ m * X.card := by
    rw [sq]
    exact Nat.mul_le_mul_right _ scale.small
  calc
    _ ≤ X.card * (P.card^3 + 3*m^2) + m * (P.card+1) * X.card^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (cube_delta lt)) _
    _ = X.card * P.card^3 + m * P.card * X.card^2 + 3 * X.card * m^2 +
        m * X.card^2 := by ring
    _ ≤ X.card * P.card^3 + m * P.card * X.card^2 + 3 * X.card * m^2 +
        m * (m * X.card) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
    _ = _ := by ring

omit [AddCommGroup G] in
private theorem sum_restrict {F F' : G → ℕ} (mono : ∀ u, F u ≤ F' u)
    {r : ℕ} (total : ∑ z, F' z ≤ (∑ z, F z) + r) (A : Finset G) :
    ∑ z ∈ A, F' z ≤ (∑ z ∈ A, F z) + r := by
  have h := sum_le_sum (s := univ \ A) (fun u _ => mono u)
  rw [← sum_sdiff (f := F') (subset_univ A), ← sum_sdiff (f := F) (subset_univ A)] at total
  omega

theorem Scale.remaining (scale : Scale m b X x) (lt : P.card < m) (hv : v ∉ P)
    (A : Finset G) :
    ∑ z ∈ A.erase v, phi m (insert v P) X x z ≤
      (∑ z ∈ A, phi m P X x z) + 4*X.card*m^2 :=
  (sum_le_sum_of_subset (erase_subset v A)).trans
    (sum_restrict (phi_mono hv m X x) (scale.mass_step lt hv) A)

theorem Scale.pick (scale : Scale m b X x) (many : m ≤ 4*A.card)
    (total : ∑ z ∈ A, phi m P X x z ≤ 6*b*X.card*m^2) :
    ∃ v ∈ A, (∀ u ∈ A, phi m P X x v ≤ phi m P X x u) ∧
      phi m P X x v ≤ 24*b*X.card*m := by
  have pm := lt_of_lt_of_le scale.pos scale.small
  obtain ⟨v, hv, low⟩ := exists_min_image A (phi m P X x) (card_pos.mp (by omega))
  refine ⟨v, hv, low, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ pm
  calc
    _ ≤ 4 * A.card * phi m P X x v := Nat.mul_le_mul_right _ many
    _ = 4 * (∑ _u ∈ A, phi m P X x v) := by rw [sum_const, smul_eq_mul, mul_assoc]
    _ ≤ 4 * (6*b*X.card*m^2) := Nat.mul_le_mul_left _ ((sum_le_sum low).trans total)
    _ = _ := by ring

theorem Controlled.insert (ok : Controlled m b P X x) (scale : Scale m b X x)
    (lt : P.card < m) (hv : v ∉ P) (low : phi m P X x v ≤ 24*b*X.card*m) :
    Controlled m b (insert v P) X x := by
  have pm := lt_of_lt_of_le scale.pos scale.small
  have bm : m ≤ b*m := Nat.le_mul_of_pos_left _ scale.pb
  have hu : U P v ≤ 24*b*m := by
    apply Nat.le_of_mul_le_mul_left _ scale.pos
    exact (Nat.le_add_right _ _).trans (low.trans (by ring_nf; exact le_rfl))
  have hw : V P X x v ≤ 24*b*X.card := by
    apply Nat.le_of_mul_le_mul_left _ pm
    exact (Nat.le_add_left _ _).trans (low.trans (by ring_nf; exact le_rfl))
  constructor
  · rw [pure_insert hv, card_insert_of_notMem hv, mul_add, mul_one]
    have := Q_le P (v+v)
    have h := ok.pure
    simp only [mul_assoc] at hu h ⊢
    omega
  · rw [mixed_insert hv, card_insert_of_notMem hv, mul_add, mul_one]
    have := freq_sq scale.cap
    have h := ok.mixed
    simp only [mul_assoc] at hw h ⊢
    omega

end ModularGame.Energy
