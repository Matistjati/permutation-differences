import ModularGame.Blend.Pivot.Bits

/-!
Comparison and update arithmetic for a single step. A blocking time may exceed one.
Its numerator is controlled via the distance to the chosen endpoint, independent of
the size of the time itself. The common denominators retain their signs.
-/

namespace ModularGame.Blend.Pivot
open Finset

/-- An explicit signed representation of a rational, with both magnitudes bounded. -/
structure Code (B : ℕ) (x : ℚ) (D C : ℤ) : Prop where
  nz : D ≠ 0
  den : D.natAbs ≤ B
  num : C.natAbs ≤ B
  value : (D : ℚ) * x = (C : ℚ)

/-- All candidate times are nonnegative, so absolute cross products suffice, even
when the determinants do not have the same sign. -/
theorem Code.cross {B : ℕ} {x y : ℚ} {D E C H : ℤ}
    (a : Code B x D C) (b : Code B y E H) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ≤ y ↔ C.natAbs * E.natAbs ≤ H.natAbs * D.natAbs) ∧
      C.natAbs * E.natAbs ≤ B^2 ∧ H.natAbs * D.natAbs ≤ B^2 := by
  rw [pow_two]
  refine ⟨?_, Nat.mul_le_mul a.num b.den, Nat.mul_le_mul b.num a.den⟩
  have pos : 0 < |(D : ℚ)| * |(E : ℚ)| :=
    mul_pos (abs_pos.mpr (by exact_mod_cast a.nz)) (abs_pos.mpr (by exact_mod_cast b.nz))
  have e : x ≤ y ↔ |(C : ℚ)| * |(E : ℚ)| ≤ |(H : ℚ)| * |(D : ℚ)| := by
    rw [← a.value, ← b.value, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy,
      ← mul_le_mul_iff_right₀ pos]
    ring_nf
  rw [← Nat.cast_le (α := ℤ), Nat.cast_mul, Nat.cast_mul]
  simp only [Int.natCast_natAbs]
  exact_mod_cast e

/-- Maximum magnitude of a numerator or denominator within the current level. -/
def budget (Q : ℤ) (d n : ℕ) := Q.natAbs * (d.factorial * n^d)

theorem Fits.budget_bound {Q : ℤ} {d n w t : ℕ} (old : Fits d w t Q)
    (dim : d ≤ 2*n) (word : 2*n ≤ 2^w) :
    budget Q d n ≤ 2^(w + 2*d*w*(t+1)) := by
  refine (Nat.mul_le_mul old.2 (Tableau.entry_bits dim word)).trans_eq ?_
  rw [← pow_add]
  congr 1
  ring

private theorem unit {h x : ℚ} (width : h = 0 ∨ h = 1) (box : 0 ≤ x ∧ x ≤ h) :
    0 ≤ x ∧ x ≤ 1 :=
  ⟨box.1, box.2.trans (by rcases width with rfl | rfl <;> simp)⟩

private theorem small {x : ℚ} (box : 0 ≤ x ∧ x ≤ 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg box.1]
  exact box.2

variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  {P : Matrix I J ℤ} {b k : I → J} {x h u : J → ℚ} {S : Finset J}
  {e : J} {d : I → ℚ} {t : ℚ} {Q : ℤ} {n : ℕ}

omit [DecidableEq J] [Fintype J] in
theorem Motion.rate (m : Motion P h b x e d t) (i : I) :
    ((square P b).det : ℚ) * d i = -(Tableau.Z (square P b) P i e : ℚ) := by
  have f (a : I) : ∑ r, (square P b a r : ℚ) * (-d r) = (P a e : ℚ) := by
    simp only [square, Matrix.of_apply, mul_neg, sum_neg_distrib, m.slope, neg_neg]
  have z := Tableau.scaled (square P b) P i e (fun r => -d r) f
  simpa only [mul_neg, neg_neg] using congrArg Neg.neg z

section Times
variable (q : State P h u S b x) (width : ∀ j, h j = 0 ∨ h j = 1)
  (given : ∀ j, Over Q (u j)) (cap : ∀ a j, (P a j).natAbs ≤ n) (nz : Q ≠ 0)
include q width given cap nz

/-- The entering column's own upper bound. -/
theorem State.cap_ratio (j : J) :
    ∃ c, Code (budget Q (Fintype.card I) n) (1 - x j) (Q*(square P b).det) c := by
  obtain ⟨lo, hi⟩ := unit (width j) (q.box j)
  obtain ⟨c, hc, bnd⟩ := ((over_one _).sub (q.denominator width given j)).bounded
    (small ⟨sub_nonneg.mpr hi, sub_le_self _ lo⟩)
  have bd : (Q*(square P b).det).natAbs ≤ budget Q (Fintype.card I) n := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Tableau.det_bound _ ((columns P b).bound cap))
  exact ⟨c, mul_ne_zero nz q.nonsing, bd, bnd.trans bd, hc⟩

/-- A nonzero basic rate gives a signed denominator Q times the pivot entry.
The numerator is the scaled displacement from the blocking endpoint. -/
theorem State.gap_ratio (m : Motion P h b x e d t) (i : I) (moving : d i ≠ 0) :
    ∃ c, Code (budget Q (Fintype.card I) n) (gap (h (b i)) (x (b i)) (d i))
      (Q*Tableau.Z (square P b) P i e) c := by
  let g := gap (h (b i)) (x (b i)) (d i)
  let y := x (b i) + g * d i
  have bound : y = 0 ∨ y = 1 := by
    rcases (gap_ok (q.box (b i)) moving).2 with lo | hi
    · exact .inl lo
    exact (width (b i)).imp (hi.trans ·) (hi.trans ·)
  have whole : Over (Q*(square P b).det) y := by
    rcases bound with lo | hi
    · rw [lo]
      exact over_zero _
    rw [hi]
    exact over_one _
  have dist : |x (b i) - y| ≤ 1 := by
    obtain ⟨lo,hi⟩ := unit (width (b i)) (q.box (b i))
    rw [abs_le]
    rcases bound with a | a <;> constructor <;> linarith
  obtain ⟨c, hc, bnd⟩ := ((q.denominator width given (b i)).sub whole).bounded dist
  have pivot : Tableau.Z (square P b) P i e ≠ 0 := by
    intro eq
    have r := m.rate i
    rw [eq, Int.cast_zero, neg_zero] at r
    exact mul_ne_zero (show ((square P b).det : ℚ) ≠ 0 by exact_mod_cast q.nonsing) moving r
  refine ⟨c, mul_ne_zero nz pivot, ?_, bnd.trans ?_, ?_⟩
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Tableau.Z_bound _ _ (columns P b) cap i e)
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Tableau.det_bound _ ((columns P b).bound cap))
  · change ((Q*Tableau.Z (square P b) P i e : ℤ) : ℚ) * g = _
    rw [← hc, Int.cast_mul, Int.cast_mul]
    dsimp only [y]
    rw [← neg_eq_iff_eq_neg.mpr (m.rate i)]
    ring

end Times

/-- The selected next coordinate is an exact fraction-free update. Both products
and their sum before division admit bounds with at most twice the magnitude bits. -/
theorem Code.update {z y : ℚ} {D E X Y R W : ℤ} {B : ℕ}
    (c : Code B z (Q*D) X) (f : Code B y (Q*E) Y) (step : Code B t (Q*E) W)
    (bound : R.natAbs ≤ B) (rate : (D : ℚ) * (y-z) = (R : ℚ) * t) :
    X * E + W * R = D * Y ∧ (X * E + W * R) / D = Y ∧
      (X * E).natAbs ≤ B^2 ∧ (W * R).natAbs ≤ B^2 ∧ (X * E + W * R).natAbs ≤ B^2 := by
  have qnz : Q ≠ 0 := left_ne_zero_of_mul c.nz
  have magn {A : ℤ} (h : (Q*A).natAbs ≤ B) : A.natAbs ≤ B := by
    rw [Int.natAbs_mul] at h
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr qnz)).trans h
  have ex : X * E + W * R = D * Y := by
    have e : (X : ℚ) * E + W * R = (D : ℚ) * Y := by
      rw [← c.value, ← f.value, ← step.value, Int.cast_mul, Int.cast_mul]
      rw [mul_assoc ((Q : ℚ) * E) t _, mul_comm t (R : ℚ), ← rate]
      ring
    exact_mod_cast e
  rw [ex, Int.mul_ediv_cancel_left _ (right_ne_zero_of_mul c.nz), pow_two,
    Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  exact ⟨rfl, rfl, Nat.mul_le_mul c.num (magn f.den), Nat.mul_le_mul step.num bound,
    Nat.mul_le_mul (magn c.den) f.num⟩

private theorem State.weight (q : State P h u S b x) (width : ∀ j, h j = 0 ∨ h j = 1)
    (given : ∀ j, Over Q (u j)) (cap : ∀ a j, (P a j).natAbs ≤ n) (nz : Q ≠ 0) (j : J) :
    ∃ c, Code (budget Q (Fintype.card I) n) (x j) (Q*(square P b).det) c := by
  obtain ⟨c, hc, bnd⟩ := (q.denominator width given j).bounded (small (unit (width j) (q.box j)))
  have bd : (Q*(square P b).det).natAbs ≤ budget Q (Fintype.card I) n := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Tableau.det_bound _ ((columns P b).bound cap))
  exact ⟨c, mul_ne_zero nz q.nonsing, bd, bnd.trans bd, hc⟩

private theorem State.speed (q : State P h u S b x) (new : e ∉ S)
    (m : Motion P h b x e d t) (cap : ∀ a j, (P a j).natAbs ≤ n) (nz : Q ≠ 0) (j : J) :
    ∃ r : ℤ, r.natAbs ≤ budget Q (Fintype.card I) n ∧
      ((square P b).det : ℚ) * (change b e x d t j - x j) = (r : ℚ) * t := by
  have h : (Fintype.card I).factorial * n ^ Fintype.card I ≤ budget Q (Fintype.card I) n :=
    Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nz)
  by_cases enter : j = e
  · subst j
    refine ⟨(square P b).det, (Tableau.det_bound _ ((columns P b).bound cap)).trans h, ?_⟩
    rw [input (q.outside new), add_sub_cancel_left]
  by_cases basicCol : j ∈ Set.range b
  · obtain ⟨i,rfl⟩ := basicCol
    refine ⟨-Tableau.Z (square P b) P i e, ?_, ?_⟩
    · rw [Int.natAbs_neg]
      exact (Tableau.Z_bound _ _ (columns P b) cap _ _).trans h
    · rw [basic q.inj (q.outside new), add_sub_cancel_left, Int.cast_neg, ← m.rate i]
      ring
  exact ⟨0, Nat.zero_le _, by rw [fixed enter basicCol, sub_self, mul_zero, Int.cast_zero, zero_mul]⟩

/-- All input integers for an update have the same size bound. The selected time
is over Q times the new determinant. For each coordinate the three codes and the
rate may be passed to Code.update to recover the new numerator by exact division. -/
theorem State.codes (q : State P h u S b x) (width : ∀ j, h j = 0 ∨ h j = 1)
    (given : ∀ j, Over Q (u j)) (cap : ∀ a j, (P a j).natAbs ≤ n) (nz : Q ≠ 0)
    (new : e ∉ S) (m : Motion P h b x e d t) (pick : Pick b e h x d t k)
    (ok : (square P k).det ≠ 0) :
    let B := budget Q (Fintype.card I) n
    ∃ W, Code B t (Q*(square P k).det) W ∧ ∀ j, ∃ X Y R,
      Code B (x j) (Q*(square P b).det) X ∧
      Code B (change b e x d t j) (Q*(square P k).det) Y ∧
      Int.natAbs R ≤ B ∧
      ((square P b).det : ℚ) * (change b e x d t j - x j) = (R : ℚ) * t := by
  have after := q.apply new m pick ok
  have et := (after.denominator width given e).sub
    ((q.nonbasic width given e (q.outside new)).mul (square P k).det)
  rw [input (q.outside new), add_sub_cancel_left] at et
  have mt := m.hit
  have one : t ≤ 1 := (le_add_of_nonneg_left (q.box e).1).trans mt.2.1.2
  obtain ⟨W, hw, bw⟩ := et.bounded (small ⟨mt.1, one⟩)
  have bd : (Q*(square P k).det).natAbs ≤ budget Q (Fintype.card I) n := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Tableau.det_bound _ ((columns P k).bound cap))
  refine ⟨W, ⟨mul_ne_zero nz ok, bd, bw.trans bd, hw⟩, fun j => ?_⟩
  obtain ⟨X, cx⟩ := q.weight width given cap nz j
  obtain ⟨Y, cy⟩ := after.weight width given cap nz j
  obtain ⟨R, br, er⟩ := q.speed new m cap nz j
  exact ⟨X,Y,R,cx,cy,br,er⟩

end ModularGame.Blend.Pivot
