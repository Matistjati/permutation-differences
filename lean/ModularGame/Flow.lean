import ModularGame.Random

/-!
# Boundary and cut estimates

We use a one-sided difference of equal-cardinality sets. The absolute
symmetric difference is twice as large. Any sequence of probability
kernels with the stated support and peak bounds can be used, with
no restrictions on the permutation chosen after smoothing.
-/
open Finset
noncomputable section
namespace ModularGame.Flow
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {D A U : Finset G} {σ : Equiv.Perm G} {k : ℕ} {a b v : G}

def shift (A : Finset G) (v : G) := A.image (fun q => q + v)

def moved (A : Finset G) (σ : Equiv.Perm G) (g : G) :=
  A.image (fun q => σ.symm q + g)

def boundary (A D : Finset G) (σ : Equiv.Perm G) :=
  A.filter fun q => ∃ g ∈ D, σ.symm q + g ∉ A

@[simp] theorem shift_card (A : Finset G) (v : G) : (shift A v).card = A.card :=
  card_image_of_injective _ (add_left_injective v)

@[simp] theorem moved_card (A : Finset G) (σ : Equiv.Perm G) (v : G) :
    (moved A σ v).card = A.card :=
  card_image_of_injective _ ((add_left_injective v).comp σ.symm.injective)

omit [AddCommGroup G] in
theorem triangle (A B C : Finset G) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro q hq
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hq
  by_cases hb : q ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)

theorem shift_diff (A B : Finset G) (v : G) :
    (shift A v \ shift B v).card = (A \ B).card := by
  unfold shift
  rw [← image_sdiff _ _ (add_left_injective v), card_image_of_injective _ (add_left_injective v)]

theorem move_diff (A : Finset G) (σ : Equiv.Perm G) (ha : a ∈ D) :
    (moved A σ a \ A).card ≤ (boundary A D σ).card := by
  rw [← moved_card (boundary A D σ) σ a]
  apply card_le_card
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,a,ha,hn⟩,rfl⟩

theorem shift_move (A : Finset G) (σ : Equiv.Perm G) (a b : G) :
    shift (moved A σ b) (a - b) = moved A σ a := by
  unfold shift moved
  rw [image_image]
  congr 1
  funext
  rw [Function.comp_apply]
  abel

theorem diff_one (A : Finset G) (σ : Equiv.Perm G) (ha : a ∈ D) (hb : b ∈ D) :
    (shift A (a - b) \ A).card ≤ 2 * (boundary A D σ).card := by
  have t := triangle (shift A (a - b)) (shift (moved A σ b) (a - b)) A
  rw [shift_diff, shift_move, card_sdiff_comm (moved_card A σ b).symm] at t
  have x := move_diff A σ ha
  have y := move_diff A σ hb
  omega

/-- All sums of k elements of D-D. This also covers the smaller
generating set obtained by fixing one of the two arguments. -/
inductive Ball (D : Finset G) : ℕ → G → Prop
  | zero : Ball D 0 0
  | step {k : ℕ} {v a b : G} (prev : Ball D k v) (ha : a ∈ D) (hb : b ∈ D) :
      Ball D (k+1) (v + (a - b))

omit [DecidableEq G] in
theorem Ball.neg (hv : Ball D k v) : Ball D k (-v) := by
  induction hv with
  | zero => rw [neg_zero]; exact .zero
  | @step k v a b _ ha hb ih =>
    rw [show -(v+(a-b)) = -v+(b-a) by abel]
    exact .step ih hb ha

theorem Ball.diff (hv : Ball D k v) (A : Finset G) (σ : Equiv.Perm G) :
    (shift A v \ A).card ≤ 2 * k * (boundary A D σ).card := by
  induction hv with
  | zero => simp [shift]
  | @step k v a b _ ha hb ih =>
    have t := triangle (shift (shift A v) (a-b)) (shift A (a-b)) A
    have e : shift (shift A v) (a-b) = shift A (v+(a-b)) := by
      simp only [shift,image_image,Function.comp_def,add_assoc]
    rw [shift_diff, e] at t
    rw [mul_add,add_mul,mul_one]
    exact t.trans (Nat.add_le_add ih (diff_one A σ ha hb))

theorem Ball.symmetric (hv : Ball D k v) (A : Finset G) (σ : Equiv.Perm G) :
    (shift A v \ A).card + (A \ shift A v).card ≤ 4 * k * (boundary A D σ).card := by
  rw [card_sdiff_comm (shift_card A v).symm]
  have t := hv.diff A σ
  linarith

variable {f g ρ : G → ℝ} {M : ℝ}

omit [AddCommGroup G] in
theorem mass_diff (A B : Finset G) (nonneg : ∀ q, 0 ≤ f q) (peak : ∀ q, f q ≤ M) :
    ∑ q ∈ A, f q ≤ (∑ q ∈ B, f q) + ((A \ B).card : ℝ) * M := by
  have sub : A ⊆ B ∪ (A \ B) := by
    intro q hq
    by_cases h : q ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hq,h⟩)
  have dis : Disjoint B (A \ B) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have e := sum_le_sum_of_subset_of_nonneg sub (f:=f) fun i _ _ => nonneg i
  rw [sum_union dis] at e
  apply e.trans
  apply add_le_add le_rfl
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (A \ B) f M (fun q _ => peak q)

theorem Ball.mass (hv : Ball D k v) (A : Finset G) (σ : Equiv.Perm G)
    (nonneg : ∀ q, 0 ≤ f q) (peak : ∀ q, f q ≤ M) :
    ∑ q ∈ A, f q ≤ (∑ q ∈ A, f (q-v)) + 2 * k * M * (boundary A D σ).card := by
  have e := mass_diff A (shift A (-v)) nonneg peak
  have diff := hv.neg.diff A σ
  rw [card_sdiff_comm (shift_card A (-v))] at diff
  have d : ((A \ shift A (-v)).card : ℝ) ≤ 2 * k * (boundary A D σ).card := by
    exact_mod_cast diff
  have m := mul_le_mul_of_nonneg_right d ((nonneg 0).trans (peak 0))
  have eq : ∑ q ∈ shift A (-v), f q = ∑ q ∈ A, f (q-v) := by
    rw [shift, sum_image (add_left_injective (-v)).injOn]
    simp only [sub_eq_add_neg]
  rw [eq] at e
  linarith

variable [Fintype G]

def smooth (f ρ : G → ℝ) (q : G) := ∑ v, ρ v * f (q-v)

/-- One smoothing step supported on k-fold differences. -/
theorem one_step (A : Finset G) (σ : Equiv.Perm G) (nonneg : ∀ q, 0 ≤ f q)
    (peak : ∀ q, f q ≤ M) (weights : ∀ v, 0 ≤ ρ v) (total : ∑ v, ρ v = 1)
    (supp : ∀ v, ρ v ≠ 0 → Ball D k v) :
    ∑ q ∈ A, f q ≤ (∑ q ∈ A, smooth f ρ q) + 2 * k * M * (boundary A D σ).card := by
  let c := 2 * (k : ℝ) * M * (boundary A D σ).card
  have term (v : G) (_ : v ∈ univ) :
      ρ v * (∑ q ∈ A, f q) ≤ ρ v * ((∑ q ∈ A, f (q-v)) + c) := by
    by_cases hv : ρ v = 0
    · simp [hv]
    · exact mul_le_mul_of_nonneg_left ((supp v hv).mass A σ nonneg peak) (weights v)
  have all := sum_le_sum term
  rw [← sum_mul, total, one_mul] at all
  simp only [mul_add, sum_add_distrib, ← sum_mul, total, one_mul, mul_sum] at all
  unfold smooth
  rw [sum_comm (s:=A)]
  exact all

/-- A chain of smoothing operations. Each step records its own radius,
kernel and peak. The rate bounds the cost per boundary vertex. -/
inductive Chain (D : Finset G) (rate : ℝ) : (G → ℝ) → (G → ℝ) → ℕ → Prop
  | start (f : G → ℝ) : Chain D rate f f 0
  | step {f g ρ : G → ℝ} {j k : ℕ} {M : ℝ} (prev : Chain D rate f g j)
      (nonneg : ∀ q, 0 ≤ g q) (peak : ∀ q, g q ≤ M)
      (weights : ∀ v, 0 ≤ ρ v) (total : ∑ v, ρ v = 1)
      (supp : ∀ v, ρ v ≠ 0 → Ball D k v) (cost : 2 * k * M ≤ rate) :
      Chain D rate f (smooth g ρ) (j+1)

variable {rate : ℝ} {j : ℕ}

theorem Chain.telescope (run : Chain D rate f g j) (A : Finset G) (σ : Equiv.Perm G) :
    ∑ q ∈ A, f q ≤ (∑ q ∈ A, g q) + j * rate * (boundary A D σ).card := by
  induction run with
  | start => simp
  | step _ nonneg peak weights total supp cost ih =>
    have step := one_step A σ nonneg peak weights total supp
    have le := mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) (boundary A D σ).card)
    push_cast
    linarith

variable {L Q R d s t F B C capacity : ℝ}

/-- The radius and peak bounds at consecutive dyadic scales imply a
uniform cost. Constants in both estimates can be folded into L. -/
theorem dyadic_cost (pos : 0 < s) (dp : 0 < d) (lp : 0 ≤ L)
    (mp : 0 ≤ M) (growth : t ≤ 2*s) (radius : (k : ℝ)*d ≤ L*t)
    (peak : M*s ≤ Q*L) (ratio : Q ≤ R*d) :
    2 * k * M ≤ 4 * R * L^2 := by
  apply le_of_mul_le_mul_right _ (mul_pos pos dp)
  have x := radius.trans (mul_le_mul_of_nonneg_left growth lp)
  have y := peak.trans (mul_le_mul_of_nonneg_right ratio lp)
  calc
    2 * (k : ℝ) * M * (s*d) = 2 * ((k:ℝ)*d) * (M*s) := by ring
    _ ≤ 2 * (L*(2*s)) * (R*d*L) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num)) y (by positivity)
        (by positivity)
    _ = _ := by ring

/-- After j ≤ L levels, a last peak at most L gives a bound for
every cut set, simultaneously for arbitrary extending permutations. -/
theorem Chain.flowcut (run : Chain D (4 * R * L^2) f g j)
    (enough : (j : ℝ) ≤ L) (rp : 0 ≤ R) (last : ∀ q, g q ≤ L)
    (A : Finset G) (σ : Equiv.Perm G) :
    ∑ q ∈ A, f q ≤ L * A.card + 4 * R * L^3 * (boundary A D σ).card := by
  apply (run.telescope A σ).trans
  apply add_le_add
  · simpa only [nsmul_eq_mul, mul_comm] using sum_le_card_nsmul A g L (fun q _ => last q)
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      (j:ℝ) * (4 * R * L^2) ≤ L * (4 * R * L^2) :=
        mul_le_mul_of_nonneg_right enough (by positivity)
      _ = _ := by ring

omit [Fintype G] in
/-- A and U record respectively the minus and plus vertices on the
source side of a cut. Lower bounds from the split arcs and the full
capacity of every crossing transition suffice for this argument. -/
theorem network_cut (A U D : Finset G) (σ : Equiv.Perm G)
    (bp : 0 ≤ B) (rp : 0 ≤ rate) (le : B + rate ≤ C)
    (mass : ∑ q ∈ A, f q ≤ B * A.card + rate * (boundary A D σ).card)
    (split : F - (∑ q ∈ A, f q) + C * (A \ U).card + B * U.card ≤ capacity)
    (jump : ∀ q ∈ U, ∀ g ∈ D, σ.symm q + g ∉ A → F ≤ capacity) :
    F ≤ capacity := by
  by_cases high : ∃ q ∈ U, ∃ g ∈ D, σ.symm q + g ∉ A
  · obtain ⟨q,hq,g,hg,exit⟩ := high
    exact jump q hq g hg exit
  have sub : boundary A D σ ⊆ A \ U := by
    intro q hq
    obtain ⟨ha,h⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨ha,fun hu => high ⟨q,hu,h⟩⟩
  have x : ((boundary A D σ).card : ℝ) ≤ (A \ U).card := by exact_mod_cast card_le_card sub
  have y : (A.card : ℝ) ≤ (A \ U).card + (U.card : ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s:=A) (t:=U)
  linarith [mul_le_mul_of_nonneg_left x rp, mul_le_mul_of_nonneg_left y bp,
    mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) (A \ U).card)]

/-- The actual capacity of a cut in the split network. -/
def cutCost (f : G → ℝ) (F B C : ℝ) (A U D : Finset G) (σ : Equiv.Perm G) : ℝ :=
  (∑ q ∈ univ \ A, f q) + C * (A \ U).card + B * U.card +
    ∑ q ∈ U, ∑ g ∈ D, if σ.symm q + g ∈ A then 0 else F

theorem Chain.cutCost_ge (run : Chain D (4 * R * L^2) f g j) (enough : (j : ℝ) ≤ L)
    (rp : 0 ≤ R) (last : ∀ q, g q ≤ L) (mass : ∑ q, f q = F) (nn : ∀ q, 0 ≤ f q)
    (sink : L ≤ B) (gate : B + 4 * R * L^3 ≤ C)
    (A U : Finset G) (σ : Equiv.Perm G) : F ≤ cutCost f F B C A U D σ := by
  have lp := (Nat.cast_nonneg j).trans enough
  have bp := lp.trans sink
  have cp : 0 ≤ C := le_trans (by positivity) gate
  have fp : 0 ≤ F := mass ▸ sum_nonneg (fun q _ => nn q)
  let w (q a : G) : ℝ := if σ.symm q + a ∈ A then 0 else F
  have wn (q a : G) : 0 ≤ w q a := by unfold w; split <;> first | exact le_rfl | exact fp
  have row (q : G) : 0 ≤ ∑ a ∈ D, w q a := sum_nonneg fun a _ => wn q a
  have e : F - ∑ q ∈ A, f q = ∑ q ∈ univ \ A, f q := by
    rw [← mass,sub_eq_iff_eq_add,(sum_sdiff (subset_univ A))]
  unfold cutCost
  apply network_cut (f:=f) (rate:=4 * R * L^3) A U D σ bp (by positivity) gate
  · exact (run.flowcut enough rp last A σ).trans
      (add_le_add (mul_le_mul_of_nonneg_right sink (Nat.cast_nonneg _)) le_rfl)
  · rw [e]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => row q)
  · intro q hq a ha exit
    have low : 0 ≤ ∑ i ∈ univ \ A, f i := sum_nonneg fun i _ => nn i
    apply le_add_of_nonneg_of_le (by positivity)
    have one : F = w q a := by simp [w,exit]
    exact (le_of_eq one).trans ((single_le_sum (f:=w q) (fun b _ => wn q b) ha).trans
      (single_le_sum (f:=fun i => ∑ b ∈ D, w i b) (fun i _ => row i) hq))

end ModularGame.Flow
