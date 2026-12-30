import ModularGame.Tail
import ModularGame.Change
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Randomizing the holes

The probability space at a given state is the product of the group
and the current holes. The state transition is the actual reversal of
the corresponding path. All averages are finite. The test function
can be any bounded, real, mean-zero function on the group.
-/
open Finset
noncomputable section
namespace ModularGame.Mixing
open Matching

variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {M : Matching I G} {x : I → G} {p : G × G} {f : G → ℝ}

def events (M : Matching I G) := (univ : Finset G) ×ˢ M.holes

def swap (M : Matching I G) (x : I → G) (p : G × G) := M.flip x p.1 p.2

def score (f : G → ℝ) (M : Matching I G) := ∑ s ∈ M.holes, f s

def factor (m : ℕ) : ℝ := 1 - 1 / m

omit [AddCommGroup G] in
theorem event_card (M : Matching I G) :
    (events M).card = Fintype.card G * M.holes.card := by simp [events]

theorem event_pos (pos : 0 < M.holes.card) : 0 < ((events M).card : ℝ) := by
  rw [event_card]
  exact_mod_cast Nat.mul_pos Fintype.card_pos pos

theorem swap_valid (ok : M.Valid x) (hp : p ∈ events M) :
    (swap M x p).Valid x := flip_valid ok (mem_holes.mp (mem_product.mp hp).2)

theorem swap_size (ok : M.Valid x) (hp : p ∈ events M) :
    (swap M x p).holes.card = M.holes.card := by
  rw [(swap_valid ok hp).card_holes, swap, flip_used,ok.card_holes]

variable {u : G → G → G}

/-- A test function identity for the uniform marginal of the new hole. -/
theorem marginal (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (u h)) (f : G → ℝ) :
    ∑ p ∈ events M, f (u p.1 p.2) = M.holes.card * ∑ t, f t := by
  rw [events,sum_product]
  have line (h : G) : ∑ s ∈ M.holes, f (u h s) = ∑ r ∈ M.vacant x, f (h-r) := by
    rw [← sum_image ((pair h).inj ok), (pair h).image ok,starts_eq,
      sum_image (show Set.InjOn (fun r => h-r) ↑(M.vacant x) from
        fun _ _ _ _ e => sub_right_inj.mp e)]
  simp only [line]
  rw [sum_comm]
  have uniform (r : G) : ∑ h, f (h-r) = ∑ h, f h := (Equiv.subRight r).sum_comp f
  simp only [uniform,sum_const,nsmul_eq_mul,ok.card_vacant]

theorem score_update (ok : M.Valid x) (pair : M.Pairing x p.1 (u p.1))
    (hp : p ∈ events M) (f : G → ℝ) :
    score f (swap M x p) = score f M - f p.2 + f (u p.1 p.2) := by
  have hs := (mem_product.mp hp).2
  obtain ⟨_,trace⟩ := pair p.2 hs
  have clear : u p.1 p.2 ∉ M.holes.erase p.2 := by
    intro bad
    obtain ⟨neq,mem⟩ := mem_erase.mp bad
    exact neq ((pair.reach hs).start_free (mem_holes.mp mem))
  unfold score swap
  rw [trace.flip_holes ok (mem_holes.mp hs), sum_insert clear, ← sum_erase_add M.holes f hs]
  ring

/-- The expected new score is exactly (1-1/m) times the old one. -/
theorem drift (ok : M.Valid x) (pos : 0 < M.holes.card) (zero : ∑ t, f t = 0) :
    ∑ p ∈ events M, score f (swap M x p) =
      (events M).card * (factor M.holes.card * score f M) := by
  choose v pair using (fun h => pairing_exists ok h)
  have old : ∑ p ∈ events M, f p.2 = Fintype.card G * score f M := by
    rw [events,sum_product]
    simp only [score,sum_const,nsmul_eq_mul,card_univ]
  have e : ∑ p ∈ events M, score f (swap M x p) =
      ∑ p ∈ events M, (score f M - f p.2 + f (v p.1 p.2)) :=
    sum_congr rfl fun p hp => score_update ok (pair p.1) hp f
  rw [e, sum_add_distrib, sum_sub_distrib, marginal ok pair, zero, old,
    sum_const,nsmul_eq_mul,event_card,Nat.cast_mul,factor]
  have hp : (M.holes.card:ℝ) ≠ 0 := by positivity
  field_simp
  ring

omit [AddCommGroup G] in
theorem score_le (M : Matching I G) (small : ∀ s, |f s| ≤ 1) :
    |score f M| ≤ M.holes.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [nsmul_eq_mul,mul_one] using
    sum_le_card_nsmul M.holes (fun s => |f s|) 1 (fun s _ => small s)

theorem bounded (ok : M.Valid x) (hp : p ∈ events M) (small : ∀ s, |f s| ≤ 1) :
    |score f (swap M x p) - factor M.holes.card * score f M| ≤ 3 := by
  choose v pair using (fun h => pairing_exists ok h)
  have pos := card_pos.mpr ⟨_,(mem_product.mp hp).2⟩
  have mean : |score f M / M.holes.card| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) M.holes.card), div_le_iff₀ (by positivity),one_mul]
    exact score_le M small
  rw [score_update ok (pair p.1) hp f, factor]
  rw [show (score f M - f p.2 + f (v p.1 p.2) -
      (1-1/M.holes.card) * score f M) =
      score f M / M.holes.card - f p.2 + f (v p.1 p.2) by ring]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add mean (small _))) (small _)).trans (by norm_num))

/-- The mean number of successful lookups in one step is at most
the assigned count divided by the number of holes. -/
theorem work (ok : M.Valid x) (pos : 0 < M.holes.card) :
    (∑ p ∈ events M, ((M.path x p.1 p.2).card : ℝ)) / (events M).card ≤
      (M.used.card : ℝ) / M.holes.card := by
  rw [div_le_iff₀ (event_pos pos)]
  have sum : ∑ p ∈ events M, (M.path x p.1 p.2).card ≤ Fintype.card G * M.used.card := by
    rw [events,sum_product]
    apply le_trans (b:=∑ _h : G, M.used.card)
    · exact sum_le_sum fun h _ => sum_path_le ok h M.holes id
        (fun _ hs => mem_holes.mp hs) (Set.injOn_id _)
    · simp
  rw [event_card,Nat.cast_mul]
  have hp : (M.holes.card:ℝ) ≠ 0 := by positivity
  rw [show (M.used.card:ℝ)/M.holes.card * (Fintype.card G * (M.holes.card:ℝ)) =
    Fintype.card G * (M.used.card:ℝ) by field_simp]
  exact_mod_cast sum

theorem chord (t y : ℝ) (hy : |y| ≤ 3) : Real.exp (t*y) ≤ Real.cosh (3*t) +
    ((Real.exp (3*t) - Real.exp (-(3*t))) / 6) * y := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have a : 0 ≤ (3+y)/6 := by linarith
  have b : 0 ≤ (3-y)/6 := by linarith
  have h := convexOn_exp.2 (Set.mem_univ (3*t)) (Set.mem_univ (-(3*t))) a b (by ring)
  simp only [smul_eq_mul] at h
  rw [show (3+y)/6 * (3*t) + (3-y)/6 * -(3*t) = t*y by ring] at h
  rw [Real.cosh_eq]
  linarith

theorem centered_exp {α : Type*} (S : Finset α) (Y : α → ℝ)
    (bound : ∀ i ∈ S, |Y i| ≤ 3) (cent : ∑ i ∈ S, Y i = 0) (t : ℝ) :
    ∑ i ∈ S, Real.exp (t * Y i) ≤ S.card * Real.exp ((3*t)^2/2) := by
  apply (sum_le_sum (fun i hi => chord t (Y i) (bound i hi))).trans
  rw [sum_add_distrib, ← mul_sum, cent, mul_zero, add_zero, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Nat.cast_nonneg _)

/-- Exponential moment bound after a single actual flip. -/
theorem one_exp (ok : M.Valid x) (pos : 0 < M.holes.card) (zero : ∑ t, f t = 0)
    (small : ∀ s, |f s| ≤ 1) (t c : ℝ) :
    (∑ p ∈ events M, Real.exp (t * score f (swap M x p) + c)) / (events M).card ≤
    Real.exp (t * (factor M.holes.card * score f M) + c + (3*t)^2/2) := by
  let μ := factor M.holes.card * score f M
  let Y := fun p => score f (swap M x p) - μ
  have cent : ∑ p ∈ events M, Y p = 0 := by
    unfold Y μ
    rw [sum_sub_distrib,drift ok pos zero,sum_const,nsmul_eq_mul,sub_self]
  have h := centered_exp (events M) Y (fun _ hp => bounded ok hp small) cent t
  have eq (p : G × G) : Real.exp (t * score f (swap M x p) + c) =
      Real.exp (t * μ + c) * Real.exp (t * Y p) := by
    rw [← Real.exp_add]
    unfold Y
    congr 1
    ring
  simp only [eq]
  rw [← mul_sum, div_le_iff₀ (event_pos pos), Real.exp_add (t * _ + c)]
  apply (mul_le_mul_of_nonneg_left h (Real.exp_nonneg (t*μ+c))).trans
  unfold μ
  exact le_of_eq (by ring)

def variance (m j : ℕ) (t : ℝ) :=
  (3*t)^2/2 * m * (1-(factor m ^ j)^2)

theorem variance_step (j : ℕ) (t : ℝ) {m : ℕ} (pos : 0 < m) :
    variance m j t + (3*(t*factor m ^ j))^2/2 ≤ variance m (j+1) t := by
  have mp : 0 < (m:ℝ) := by positivity
  have le : 1 ≤ (m : ℝ) := by exact_mod_cast pos
  have ht : 1 ≤ m * (1 - (factor m)^2) := by
    unfold factor
    field_simp
    linarith
  have gap := mul_le_mul_of_nonneg_left ht (show 0 ≤ (3 * (t * factor m ^ j))^2/2 by positivity)
  unfold variance
  rw [pow_succ (factor m) j]
  linarith

/-- Expected terminal payoff after j repetitions, drawing a fresh
uniform reflection and hole at each node of the decision tree. -/
def forecast (x : I → G) (pay : Matching I G → ℝ) : ℕ → Matching I G → ℝ
  | 0, M => pay M
  | j+1, M => (∑ p ∈ events M, forecast x pay j (swap M x p)) / (events M).card

theorem forecast_exp (ok : M.Valid x) (pos : 0 < M.holes.card) (zero : ∑ t, f t = 0)
    (small : ∀ s, |f s| ≤ 1) (t c : ℝ) (j : ℕ) {pay : Matching I G → ℝ}
    (dom : ∀ N, pay N ≤ Real.exp (t * score f N + c)) :
    forecast x pay j M ≤
      Real.exp (t * factor M.holes.card ^ j * score f M + c + variance M.holes.card j t) := by
  induction j generalizing M with
  | zero => simpa [forecast,variance] using dom M
  | succ j ih =>
    let m := M.holes.card
    let a := t * factor m ^ j
    let b := c + variance m j t
    have children (p : G × G) (hp : p ∈ events M) :
        forecast x pay j (swap M x p) ≤ Real.exp (a * score f (swap M x p) + b) := by
      have size := swap_size ok hp
      have child := ih (swap_valid ok hp) (by rwa [size])
      rw [size,add_assoc] at child
      exact child
    rw [forecast]
    apply (div_le_div_of_nonneg_right (sum_le_sum children) (Nat.cast_nonneg _)).trans
    apply (one_exp ok pos zero small a b).trans
    apply Real.exp_le_exp.mpr
    unfold a b m
    rw [pow_succ (factor M.holes.card) j]
    linarith [variance_step j t pos]

def bias (m j : ℕ) := Real.exp (-(j:ℝ)/m) * m

omit [AddCommGroup G] in
theorem bias_le (pos : 0 < M.holes.card) (small : ∀ s, |f s| ≤ 1) (j : ℕ) :
    factor M.holes.card ^ j * score f M ≤ bias M.holes.card j := by
  let m := M.holes.card
  have le : 1 ≤ (m : ℝ) := by exact_mod_cast pos
  have nn : 0 ≤ factor m := by
    unfold factor
    exact sub_nonneg.mpr (div_le_one_of_le₀ le (by positivity))
  have hi : factor m ≤ Real.exp (-1/m) := by
    unfold factor
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(1/(m:ℝ)))]
  calc
    _ ≤ factor m ^ j * m := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (score_le M small)) (pow_nonneg nn _)
    _ ≤ Real.exp (-1/m) ^ j * m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn hi j) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Real.exp_nat_mul, show (j:ℝ) * (-1/m) = -(j:ℝ)/m by ring]
      rfl

/-- Subgaussian upper tail, including the contribution from the initial
state. Apply to the negated test function to bound the lower tail. -/
theorem upper_tail (ok : M.Valid x) (pos : 0 < M.holes.card) (zero : ∑ t, f t = 0)
    (small : ∀ s, |f s| ≤ 1) (j : ℕ) {a : ℝ} (ap : 0 ≤ a) :
    forecast x (fun N => if bias M.holes.card j + a ≤ score f N then 1 else 0) j M ≤
      Real.exp (-(a^2)/(18*M.holes.card)) := by
  let m := M.holes.card
  let t := a / (9*m)
  have tp : 0 ≤ t := by unfold t; positivity
  apply (forecast_exp ok pos zero small t (-(t * (bias m j + a))) j ?_).trans
  · apply Real.exp_le_exp.mpr
    have est := mul_le_mul_of_nonneg_left (bias_le pos small j) tp
    have var : variance m j t ≤ (3*t)^2/2*m := by
      unfold variance
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
    have val : -t * a + (3*t)^2/2*m = -(a^2)/(18*m) := by
      have pn : (m:ℝ) ≠ 0 := by unfold m; positivity
      unfold t
      field_simp
      ring
    unfold m at *
    linarith
  · intro N
    split
    next hi =>
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hi tp)
    next => exact Real.exp_nonneg _

theorem forecast_add (x : I → G) (f g : Matching I G → ℝ) (M : Matching I G) (j : ℕ) :
    forecast x (fun N => f N + g N) j M = forecast x f j M + forecast x g j M := by
  induction j generalizing M with
  | zero => rfl
  | succ j ih => simp only [forecast,ih,sum_add_distrib,add_div]

theorem forecast_mono (x : I → G) {f g : Matching I G → ℝ}
    (le : ∀ N, f N ≤ g N) (M : Matching I G) (j : ℕ) :
    forecast x f j M ≤ forecast x g j M := by
  induction j generalizing M with
  | zero => exact le M
  | succ j ih =>
    simp only [forecast]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih _) (Nat.cast_nonneg _)

theorem forecast_sum {α : Type*} (x : I → G) (u : Finset α)
    (f : α → Matching I G → ℝ) (M : Matching I G) (j : ℕ) :
    forecast x (fun N => ∑ i ∈ u, f i N) j M = ∑ i ∈ u, forecast x (f i) j M := by
  induction j generalizing M with
  | zero => rfl
  | succ j ih =>
    simp only [forecast,ih,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]

theorem two_tail (ok : M.Valid x) (pos : 0 < M.holes.card) (zero : ∑ t, f t = 0)
    (small : ∀ s, |f s| ≤ 1) (j : ℕ) {a : ℝ} (ap : 0 ≤ a) :
    forecast x (fun N => if bias M.holes.card j + a ≤ |score f N| then 1 else 0) j M ≤
      2 * Real.exp (-(a^2)/(18*M.holes.card)) := by
  have hi := upper_tail ok pos zero small j ap
  have lo := upper_tail (f:=fun s => -f s) ok pos (by simp [zero])
    (fun s => by simpa using small s) j ap
  rw [two_mul]
  apply le_trans _ (add_le_add hi lo)
  rw [← forecast_add]
  apply forecast_mono
  intro N
  rw [show score (fun s => -f s) N = -score f N from sum_neg_distrib f]
  split_ifs <;> norm_num
  all_goals rename_i h h1 h2
  all_goals rcases le_abs.mp h with x | y <;> linarith

/-- A simultaneous bound for a finite collection of real test functions. -/
theorem flat {α : Type*} (u : Finset α) (test : α → G → ℝ)
    (ok : M.Valid x) (pos : 0 < M.holes.card)
    (zero : ∀ i ∈ u, ∑ t, test i t = 0) (small : ∀ i ∈ u, ∀ s, |test i s| ≤ 1)
    (j : ℕ) {a : ℝ} (ap : 0 ≤ a) :
    forecast x (fun N => if ∃ i ∈ u, bias M.holes.card j + a ≤ |score (test i) N|
        then 1 else 0) j M ≤
      u.card * (2 * Real.exp (-(a^2)/(18*M.holes.card))) := by
  let bad (i : α) (N : Matching I G) : ℝ :=
    if bias M.holes.card j + a ≤ |score (test i) N| then 1 else 0
  have bound (i : α) (hi : i ∈ u) :
      forecast x (bad i) j M ≤ 2 * Real.exp (-(a^2)/(18*M.holes.card)) :=
    two_tail ok pos (zero i hi) (small i hi) j ap
  have all := sum_le_card_nsmul _ _ _ bound
  rw [nsmul_eq_mul,← forecast_sum] at all
  apply le_trans _ all
  apply forecast_mono
  intro N
  have nn (i : α) (_ : i ∈ u) : 0 ≤ bad i N := by unfold bad; split <;> norm_num
  split
  next h =>
    obtain ⟨i,hi,large⟩ := h
    exact (le_of_eq (show 1 = bad i N by simp [bad,large])).trans (single_le_sum nn hi)
  next => exact sum_nonneg nn

def cost (x : I → G) : ℕ → Matching I G → ℝ
  | 0, _ => 0
  | j+1, M => (∑ p ∈ events M, (((M.path x p.1 p.2).card : ℝ) +
    cost x j (swap M x p))) / (events M).card

theorem cost_bound (ok : M.Valid x) (pos : 0 < M.holes.card) (j : ℕ) :
    cost x j M ≤ j * ((M.used.card : ℝ) / M.holes.card) := by
  induction j generalizing M with
  | zero => simp [cost]
  | succ j ih =>
    have child (p : G × G) (hp : p ∈ events M) :
        cost x j (swap M x p) ≤ j * ((M.used.card : ℝ) / M.holes.card) := by
      have size := swap_size ok hp
      have e := ih (swap_valid ok hp) (by rwa [size])
      rw [size,swap,flip_used] at e
      exact e
    rw [cost,sum_add_distrib,add_div,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine add_le_add ?_ (work ok pos)
    rw [div_le_iff₀ (event_pos pos),mul_comm _ ((events M).card:ℝ)]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ child

end ModularGame.Mixing
