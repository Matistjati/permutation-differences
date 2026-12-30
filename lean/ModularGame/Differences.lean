import ModularGame.Cover

/-!
# Difference estimates via conditional exponential moments

We bound the total weight of ordered pairs in the final set. A fresh
sample contributes at most its incident weight. A degree threshold
controls each increment until the bound first fails. The preceding
coverage argument then transfers this estimate to the actual holes.
-/
open Finset
noncomputable section
namespace ModularGame.Mixing
open Matching

variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {M : Matching I G} {x : I → G} {w : G → ℝ} {S T : Finset G} {K : ℝ}

def weight (w : G → ℝ) (S : Finset G) := ∑ a ∈ S, ∑ b ∈ S, w (a-b)

def incident (w : G → ℝ) (S : Finset G) (v : G) :=
  ∑ a ∈ S, (w (v-a) + w (a-v))

omit [Fintype G] [DecidableEq G] in
theorem incident_nn (nn : ∀ t, 0 ≤ w t) (S : Finset G) (v : G) :
    0 ≤ incident w S v :=
  sum_nonneg fun _ _ => add_nonneg (nn _) (nn _)

omit [Fintype G] [DecidableEq G] in
theorem incident_mono (nn : ∀ t, 0 ≤ w t) (sub : S ⊆ T) (v : G) :
    incident w S v ≤ incident w T v :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => add_nonneg (nn _) (nn _)

omit [Fintype G] [DecidableEq G] in
theorem weight_mono (nn : ∀ t, 0 ≤ w t) (sub : S ⊆ T) :
    weight w S ≤ weight w T := by
  apply le_trans (b:=∑ a ∈ S, ∑ b ∈ T, w (a-b))
  · exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => nn _
  · exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sum_nonneg fun _ _ => nn _

omit [Fintype G] in
theorem weight_insert (nn : ∀ t, 0 ≤ w t) (zero : w 0 = 0)
    (S : Finset G) (v : G) :
    weight w (insert v S) ≤ weight w S + incident w S v := by
  by_cases hv : v ∈ S
  · rw [insert_eq_of_mem hv]
    exact le_add_of_nonneg_right (incident_nn nn S v)
  · simp only [weight,incident,sum_insert hv,sum_add_distrib,sub_self,zero]
    exact le_of_eq (by ring)

omit [DecidableEq G] in
theorem incident_univ (w : G → ℝ) (v : G) :
    incident w univ v = 2 * ∑ a, w a := by
  have a : ∑ t, w (v-t) = ∑ t, w t := (Equiv.subLeft v).sum_comp w
  have b : ∑ t, w (t-v) = ∑ t, w t := (Equiv.subRight v).sum_comp w
  rw [incident,sum_add_distrib,a,b,two_mul]

omit [DecidableEq G] in
theorem incident_sum (w : G → ℝ) (S : Finset G) :
    ∑ v, incident w S v = S.card * (2 * ∑ a, w a) := by
  unfold incident
  rw [sum_comm]
  have line (a : G) : ∑ v, (w (v-a)+w (a-v)) = 2 * ∑ t, w t := by
    have e : ∑ t, w (a-t) = ∑ t, w t := (Equiv.subLeft a).sum_comp w
    have g : ∑ t, w (t-a) = ∑ t, w t := (Equiv.subRight a).sum_comp w
    rw [sum_add_distrib,e,g,two_mul]
  simp only [line,sum_const,nsmul_eq_mul]

def controlled (w : G → ℝ) (K : ℝ) (S : Finset G) := ∀ v, incident w S v ≤ K

open scoped Classical in
def limited (w : G → ℝ) (K L : ℝ) (S : Finset G) : ℝ :=
  if L ≤ weight w S ∧ controlled w K S then 1 else 0

def heavy (w : G → ℝ) (L : ℝ) (S : Finset G) : ℝ :=
  if L ≤ weight w S then 1 else 0

omit [AddCommGroup G] in
theorem iid_mono {f g : Finset G → ℝ} (le : ∀ S, f S ≤ g S)
    (j : ℕ) (S : Finset G) : iid f j S ≤ iid g j S := by
  induction j generalizing S with
  | zero => exact le S
  | succ j ih =>
    simp only [iid]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih _) (Nat.cast_nonneg _)

omit [AddCommGroup G] in
theorem iid_add (f g : Finset G → ℝ) (j : ℕ) (S : Finset G) :
    iid (fun T => f T + g T) j S = iid f j S + iid g j S := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih => simp only [iid,ih,sum_add_distrib,add_div]

omit [AddCommGroup G] in
theorem iid_sum (f : G → Finset G → ℝ) (j : ℕ) (S : Finset G) :
    iid (fun T => ∑ i, f i T) j S = ∑ i, iid (f i) j S := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
    simp only [iid,ih,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]

theorem stopped (nn : ∀ t, 0 ≤ w t) (bad : ¬ controlled w K S) (L : ℝ) (j : ℕ) :
    iid (limited w K L) j S = 0 := by
  induction j generalizing S with
  | zero => simp [iid,limited,bad]
  | succ j ih =>
    have child (v : G) : iid (limited w K L) j (insert v S) = 0 :=
      ih (fun ok => bad fun a => (incident_mono nn (subset_insert v S) a).trans (ok a))
    simp [iid,child]

omit [DecidableEq G] in
theorem step_rate (w : G → ℝ) (S : Finset G) (K : ℝ) :
    2 * mean (fun v => incident w S v / K) = S.card * (4 * mean w / K) := by
  unfold mean
  simp only [div_eq_mul_inv,← sum_mul,incident_sum]
  ring

theorem iid_limited (nn : ∀ t, 0 ≤ w t) (zero : w 0 = 0)
    (kp : 0 < K) (L : ℝ) (j : ℕ) (S : Finset G) :
    iid (limited w K L) j S ≤ Real.exp ((weight w S - L)/K +
      j * ((S.card:ℝ) + j) * (4*mean w/K)) := by
  induction j generalizing S with
  | zero =>
    simp only [iid, limited,Nat.cast_zero,zero_mul,add_zero]
    split
    next hi =>
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact div_nonneg (sub_nonneg.mpr hi.1) kp.le
    next => exact Real.exp_nonneg _
  | succ j ih =>
    by_cases ok : controlled w K S
    · let r := 4 * mean w / K
      let a := (weight w S - L)/K + j * ((S.card:ℝ) + 1 + j) * r
      let y (v : G) := incident w S v / K
      have wp : 0 ≤ mean w := div_nonneg (sum_nonneg fun t _ => nn t) (by positivity)
      have rp : 0 ≤ r := by unfold r; positivity
      have nn' (v : G) : 0 ≤ y v := div_nonneg (incident_nn nn S v) kp.le
      have le' (v : G) : y v ≤ 1 := div_le_one_of_le₀ (ok v) kp.le
      have term (v : G) (_ : v ∈ univ) :
          iid (limited w K L) j (insert v S) ≤ Real.exp a * Real.exp (y v) := by
        rw [← Real.exp_add]
        apply (ih (insert v S)).trans
        apply Real.exp_le_exp.mpr
        have wid := div_le_div_of_nonneg_right (weight_insert nn zero S v) kp.le
        have size : ((insert v S).card:ℝ) ≤ S.card+1 := by exact_mod_cast card_insert_le v S
        have aux := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add_left size (j:ℝ)) (Nat.cast_nonneg (α:=ℝ) j)) rp
        unfold a y
        unfold r at *
        simp only [add_div,sub_div] at wid ⊢
        linarith
      rw [iid]
      apply (div_le_div_of_nonneg_right (sum_le_sum term) (Nat.cast_nonneg _)).trans
      rw [← mul_sum, mul_div_assoc]
      apply (mul_le_mul_of_nonneg_left (nonneg_exp nn' le') (Real.exp_nonneg _)).trans
      rw [← Real.exp_add,Real.exp_le_exp,Nat.cast_succ]
      unfold y a
      rw [step_rate]
      unfold r at *
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) rp]
    · rw [stopped nn ok]
      exact Real.exp_nonneg _

def degreeTest (w : G → ℝ) (v t : G) := (w (v-t) + w (t-v)) / 2

omit [Fintype G] [DecidableEq G] in
theorem degree_eq (w : G → ℝ) (v : G) (S : Finset G) :
    ∑ t ∈ S, degreeTest w v t = incident w S v / 2 := by
  simp only [degreeTest,incident,div_eq_mul_inv,← sum_mul]

omit [DecidableEq G] in
theorem degree_mean (w : G → ℝ) (v : G) : mean (degreeTest w v) = mean w := by
  rw [mean,degree_eq,incident_univ,mean]
  ring

theorem degree_tail (nn : ∀ t, 0 ≤ w t) (le : ∀ t, w t ≤ 1)
    (K : ℝ) (j : ℕ) (v : G) :
    iid (excess (degreeTest w v) (K/2)) j ∅ ≤
      Real.exp (-(K/2) + j * (2 * mean w)) := by
  have n (t : G) : 0 ≤ degreeTest w v t :=
    div_nonneg (add_nonneg (nn _) (nn _)) (by norm_num)
  have l (t : G) : degreeTest w v t ≤ 1 := by
    unfold degreeTest
    linarith [le (v-t),le (t-v)]
  simpa only [sum_empty,zero_sub,degree_mean] using iid_excess n l (K/2) j ∅

omit [DecidableEq G] in
theorem bad_union (w : G → ℝ) (K L : ℝ) (S : Finset G) :
    heavy w L S ≤ limited w K L S + ∑ v, excess (degreeTest w v) (K/2) S := by
  have nn (v : G) (_ : v ∈ univ) : 0 ≤ excess (degreeTest w v) (K/2) S := by
    unfold excess; split <;> norm_num
  by_cases ok : controlled w K S
  · have eq : heavy w L S = limited w K L S := by simp [limited,heavy,ok]
    rw [eq]
    exact le_add_of_nonneg_right (sum_nonneg nn)
  · unfold controlled at ok
    push Not at ok
    obtain ⟨v,hv⟩ := ok
    have e : excess (degreeTest w v) (K/2) S = 1 := by
      unfold excess
      rw [degree_eq,ite_eq_left (by linarith)]
    have hi : heavy w L S ≤ 1 := by unfold heavy; split <;> norm_num
    have lo : 0 ≤ limited w K L S := by unfold limited; split <;> norm_num
    exact le_add_of_nonneg_of_le lo (hi.trans (e ▸ single_le_sum nn (mem_univ v)))

theorem weight_coupon (ok : M.Valid x) (pos : 0 < M.holes.card)
    (nn : ∀ t, 0 ≤ w t) (L : ℝ) (j : ℕ) :
    forecast x (fun N => heavy w L N.holes) j M ≤
      bias M.holes.card j + iid (heavy w L) j ∅ := by
  apply increasing ok pos (heavy w L)
  · intro S; unfold heavy; split <;> norm_num
  · intro S; unfold heavy; split <;> norm_num
  · intro S T sub
    have e := weight_mono nn sub
    unfold heavy
    split_ifs <;> norm_num
    all_goals linarith

/-- Upper tail for all ordered pairs in any prescribed weighted set
of nonzero differences. K is the degree threshold. -/
theorem weighted (ok : M.Valid x) (pos : 0 < M.holes.card)
    (nn : ∀ t, 0 ≤ w t) (le : ∀ t, w t ≤ 1) (zero : w 0 = 0)
    (kp : 0 < K) (L : ℝ) (j : ℕ) :
    forecast x (fun N => heavy w L N.holes) j M ≤
      bias M.holes.card j + (Real.exp (-L/K + j*j*(4 * mean w/K)) +
      Fintype.card G * Real.exp (-(K/2) + j * (2 * mean w))) := by
  apply (weight_coupon ok pos nn L j).trans
  apply add_le_add le_rfl
  apply (iid_mono (bad_union w K L) j ∅).trans
  rw [iid_add,iid_sum (fun v => excess (degreeTest w v) (K/2))]
  apply add_le_add
  · simpa only [weight,sum_empty,zero_sub,card_empty,Nat.cast_zero,zero_add] using
      iid_limited nn zero kp L j ∅
  · simpa only [nsmul_eq_mul,card_univ] using sum_le_card_nsmul univ _ _
      (fun v _ => degree_tail nn le K j v)

/-- Unit total weight makes K=2 a deterministic incident bound. -/
theorem unit_weight (ok : M.Valid x) (pos : 0 < M.holes.card)
    (nn : ∀ t, 0 ≤ w t) (mass : ∑ t, w t = 1) (zero : w 0 = 0)
    (L : ℝ) (j : ℕ) :
    forecast x (fun N => heavy w L N.holes) j M ≤
      bias M.holes.card j + Real.exp (-L/2 + 2*(j:ℝ)^2/Fintype.card G) := by
  have eq : heavy w L = limited w 2 L := by
    funext S
    have good : controlled w 2 S := by
      intro v
      apply (incident_mono nn (subset_univ S) v).trans
      rw [incident_univ,mass,mul_one]
    simp [heavy,limited,good]
  apply (weight_coupon ok pos nn L j).trans
  apply add_le_add le_rfl
  rw [eq]
  apply (iid_limited nn zero (by norm_num : (0:ℝ)<2) L j ∅).trans
  apply Real.exp_le_exp.mpr
  rw [weight, sum_empty, card_empty, Nat.cast_zero, mean, mass]
  exact le_of_eq (by ring)

def point (z t : G) : ℝ := if t = z then 1 else 0

def overlap (S : Finset G) (z : G) := (S ∩ S.image (fun v => v+z)).card

omit [Fintype G] in
theorem weight_point (z : G) (S : Finset G) :
    weight (point z) S = overlap S z := by
  have line (a : G) : ∑ b ∈ S, point z (a-b) = if a-z ∈ S then 1 else 0 := by
    have e (b : G) : a-b=z ↔ b=a-z := by
      constructor
      · intro h; rw [← h,sub_sub_cancel]
      · intro h; rw [h,sub_sub_cancel]
    simp only [point,e]
    rw [sum_ite_eq' S (a-z) (fun _ => 1)]
  have eq : S.filter (fun a => a-z ∈ S) = S ∩ S.image (fun v => v+z) := by
    ext a
    rw [mem_filter,mem_inter]
    apply and_congr_right
    intro _
    constructor
    · exact fun h => mem_image.mpr ⟨a-z,h,sub_add_cancel _ _⟩
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      rwa [add_sub_cancel_right]
  unfold weight overlap
  simp only [line,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]

/-- Difference estimate for any fixed nonzero group element. -/
theorem difference (ok : M.Valid x) (pos : 0 < M.holes.card) {z : G} (nz : z ≠ 0)
    (L : ℝ) (j : ℕ) :
    forecast x (fun N => if L ≤ (overlap N.holes z:ℝ) then 1 else 0) j M ≤
      bias M.holes.card j + Real.exp (-L/2 + 2*(j:ℝ)^2/Fintype.card G) := by
  have nn (t : G) : 0 ≤ point z t := by unfold point; split <;> norm_num
  have mass : ∑ t, point z t = 1 := by simp [point]
  have zero : point z 0 = 0 := by simp [point,nz.symm]
  simpa only [heavy,weight_point] using unit_weight ok pos nn mass zero L j

def mask (D : Finset G) (t : G) : ℝ := if t ∈ D then 1 else 0

omit [Fintype G] in
theorem weight_mask (D S : Finset G) :
    weight (mask D) S = ∑ z ∈ D, (overlap S z:ℝ) := by
  have rep (t : G) : mask D t = ∑ z ∈ D, point z t := by simp [mask,point]
  simp only [← weight_point,weight,rep]
  apply Eq.trans _ (sum_comm (s:=S) (t:=D))
  exact sum_congr rfl fun _ _ => sum_comm

/-- Sums of overlaps over any prescribed set D of nonzero differences. -/
theorem difference_set (ok : M.Valid x) (pos : 0 < M.holes.card)
    (D : Finset G) (nz : 0 ∉ D) (kp : 0 < K) (L : ℝ) (j : ℕ) :
    forecast x (fun N => if L ≤ ∑ z ∈ D, (overlap N.holes z:ℝ) then 1 else 0) j M ≤
      bias M.holes.card j +
        (Real.exp (-L/K + j*j*(4 * (D.card / (Fintype.card G:ℝ))/K)) +
         Fintype.card G * Real.exp (-(K/2) + j * (2 * (D.card / (Fintype.card G:ℝ))))) := by
  have nn (t : G) : 0 ≤ mask D t := by unfold mask; split <;> norm_num
  have le (t : G) : mask D t ≤ 1 := by unfold mask; split <;> norm_num
  have zero : mask D 0 = 0 := by simp [mask,nz]
  have e : mean (mask D) = (D.card : ℝ) / Fintype.card G := by
    rw [mean]
    simp [mask]
  simpa only [heavy,weight_mask,e] using weighted ok pos nn le zero kp L j

end ModularGame.Mixing
