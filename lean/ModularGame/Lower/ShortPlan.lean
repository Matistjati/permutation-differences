import ModularGame.Lower.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sampling a pending occurrence and choosing the shorter path

The budget is a smooth upper envelope, with scale r³ = n f. The annotation
of a tree is the exact expected number of traversed old arcs on the paths
actually reversed. The order of the holes determines the tie rule.
-/

open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower

def allowance (n r m : ℝ) : ℝ := 8*n*r*(1 - Real.sqrt r / Real.sqrt (m+r))

theorem allowance_nonneg {n r m : ℝ} (hn : 0 ≤ n) (hr : 0 < r) (hm : 0 ≤ m) :
    0 ≤ allowance n r m := by
  have a : Real.sqrt r / Real.sqrt (m+r) ≤ 1 :=
    (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt (by linarith))
  exact mul_nonneg (by positivity) (sub_nonneg.mpr a)

theorem allowance_le {n r m : ℝ} (hn : 0 ≤ n) (hr : 0 < r) :
    allowance n r m ≤ 8*n*r := by
  apply mul_le_of_le_one_right (by positivity)
  exact sub_le_self _ (by positivity)

/-- A single potential drop pays for either of the two bounds in the paper. -/
theorem allowance_step {m v n r : ℝ} (hm : 2 ≤ m) (hr : 0 < r) (hn : 0 < n)
    (hv : 0 ≤ v) (small : v ≤ n) (large : v^2 * (m * (m * (m-1))) ≤ n^2 * r^3) :
    v ≤ allowance n r m - allowance n r (m-1) := by
  have pm : 0 < m := by linarith
  have p : 0 < m-1+r := by linarith
  have sq : v^2 * (m+r)^3 ≤ 16 * n^2 * r^3 := by
    rcases le_total m r with h|h
    · calc
        _ ≤ n^2 * (r+r)^3 := by gcongr
        _ = 8 * n^2 * r^3 := by ring
        _ ≤ _ := by gcongr; norm_num
    · calc
        _ ≤ v^2 * (m+m)^3 := by gcongr
        _ = 8 * v^2 * m^2 * m := by ring
        _ ≤ 8 * v^2 * m^2 * (2*(m-1)) := by gcongr; linarith
        _ = 16 * (v^2 * (m * (m * (m-1)))) := by ring
        _ ≤ 16 * (n^2 * r^3) := by gcongr
        _ = _ := by ring
  let a := Real.sqrt (m+r)
  let b := Real.sqrt (m-1+r)
  have pa : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have pb : 0 < b := Real.sqrt_pos.mpr p
  have ha : a^2 = m+r := Real.sq_sqrt (by positivity)
  have hb : b^2 = m-1+r := Real.sq_sqrt p.le
  have ba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have middle : v * a * (m+r) ≤ 4*n*r*Real.sqrt r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, ha, mul_pow, Real.sq_sqrt hr.le]
    convert sq using 1 <;> ring
  have prod : 0 < a*b*(a+b) := by positivity
  apply le_of_mul_le_mul_right _ prod
  calc
    _ ≤ v*(a*a*(a+a)) := by gcongr
    _ = 2*(v*a*(m+r)) := by rw [← ha]; ring
    _ ≤ 2*(4*n*r*Real.sqrt r) := by gcongr
    _ = 8*n*r*Real.sqrt r*(a^2-b^2) := by rw [ha,hb]; ring
    _ = (allowance n r m - allowance n r (m-1)) * (a*b*(a+b)) := by
      change _ = (8*n*r*(1 - Real.sqrt r/a) - 8*n*r*(1 - Real.sqrt r/b)) * _
      field_simp
      ring

variable {I G : Type*} [AddCommGroup G]
  {M : Matching I G} {x : I → G} {p : G × G} {i : I}

def choosePair (M : Matching I G) (x : I → G) (i : I) (p : G × G) : G × G :=
  if M.toll x i p ≤ M.toll x i p.swap then p else p.swap

theorem toll_choosePair : M.toll x i (choosePair M x i p) = short M x (x i) p := by
  change _ = min (M.toll x i p) (M.toll x i p.swap)
  unfold choosePair
  split
  next h => exact (min_eq_left h).symm
  next h => exact (min_eq_right (not_le.mp h).le).symm

variable [Fintype G] [DecidableEq G] [DecidableEq I]

omit [DecidableEq I] in
theorem choosePair_mem (hp : p ∈ M.holes.offDiag) (x : I → G) (i : I) :
    choosePair M x i p ∈ M.holes.offDiag := by
  obtain ⟨hs,ht,hne⟩ := mem_offDiag.mp hp
  unfold choosePair
  split
  · exact hp
  · exact mem_offDiag.mpr ⟨ht,hs,hne.symm⟩

def takeShort (M : Matching I G) (x : I → G) (i : I) (p : G × G) :=
  M.draw x i (choosePair M x i p)

theorem takeShort_exec (ok : M.Valid x) (hi : i ∉ M.used) (hp : p ∈ M.holes.offDiag) :
    Exec x M (takeShort M x i p) (short M x (x i) p) := by
  rw [← toll_choosePair]
  exact draw_exec ok hi (choosePair_mem hp x i)

variable [Fintype I]

def choices (M : Matching I G) := M.pending ×ˢ M.holes.offDiag

inductive ShortPlan (x : I → G) : Matching I G → ℝ → Prop
  | leaf {M : Matching I G} (one : M.pending.card = 1) : ShortPlan x M 0
  | node {M : Matching I G} (two : 1 < M.holes.card) {c : I × G × G → ℝ}
      (children : ∀ z ∈ choices M, ShortPlan x (takeShort M x z.1 z.2) (c z)) :
      ShortPlan x M ((∑ z ∈ choices M, ((short M x (x z.1) z.2 : ℝ) + c z)) /
        (choices M).card)

theorem shortPlan_exists {M : Matching I G} (ok : M.Valid x) (card : Fintype.card I = Fintype.card G)
    (pos : 0 < M.pending.card) : ∃ c, ShortPlan x M c := by
  by_cases two : 1 < M.pending.card
  · have hh : 1 < M.holes.card := by rwa [← ok.pending_holes card]
    have sub : ∀ z, ∃ c, z ∈ choices M → ShortPlan x (takeShort M x z.1 z.2) c := by
      intro z
      by_cases hz : z ∈ choices M
      · obtain ⟨hi,hp⟩ := mem_product.mp hz
        have next := (takeShort_exec ok (mem_pending.mp hi) hp).valid ok
        have shrink : (takeShort M x z.1 z.2).pending.card = M.pending.card - 1 := by
          rw [takeShort, draw, pending_extend, card_erase_of_mem hi]
        obtain ⟨c,hc⟩ := shortPlan_exists next card (by rw [shrink]; omega)
        exact ⟨c,fun _ => hc⟩
      · exact ⟨0,fun h => (hz h).elim⟩
    choose c hc using sub
    exact ⟨_,.node hh hc⟩
  · exact ⟨0,.leaf (by omega)⟩
termination_by M.pending.card
decreasing_by rw [shrink]; omega

variable {f : ℕ} {r : ℝ} {c : ℝ}

theorem pending_step (ok : M.Valid x) (card : Fintype.card I = Fintype.card G)
    (multi : ∀ a, (univ.filter fun i => x i = a).card ≤ f) (two : 1 < M.holes.card)
    (hr : 0 < r) (cube : r^3 = (Fintype.card G : ℝ) * f) :
    avgShort M x M.pending x ≤ allowance (Fintype.card G) r M.holes.card -
      allowance (Fintype.card G) r (M.holes.card-1) := by
  have pm : 2 ≤ (M.holes.card : ℝ) := by exact_mod_cast two
  have hn : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have ne : M.pending.Nonempty := card_pos.mp (by rw [ok.pending_holes card]; omega)
  have old : (M.used.card : ℝ) ≤ Fintype.card G := Nat.cast_le.mpr ok.card_used_le
  apply allowance_step pm hr hn
  · unfold avgShort
    positivity
  · exact (avgShort_half ok two ne x).trans (by linarith)
  · have step := avgShort_square (f := f) (y := x) ok two ne
      (fun a => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (multi a))
    have den := denom_pos two ne
    rw [denom two, ok.pending_holes card] at den step
    refine ((le_div_iff₀ den).mp step).trans ?_
    rw [cube]
    calc
      _ ≤ (f : ℝ) * (Fintype.card G * (Fintype.card G : ℝ)^2) := by gcongr
      _ = _ := by ring

theorem ShortPlan.bound (plan : ShortPlan x M c) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G)
    (multi : ∀ a, (univ.filter fun i => x i = a).card ≤ f)
    (hr : 0 < r) (cube : r^3 = (Fintype.card G : ℝ) * f) :
    c ≤ allowance (Fintype.card G) r M.holes.card := by
  induction plan with
  | leaf => exact allowance_nonneg (Nat.cast_nonneg _) hr (Nat.cast_nonneg _)
  | @node M two c _ ih =>
    let b := allowance (Fintype.card G) r (M.holes.card - (1:ℝ))
    have ne : M.pending.Nonempty := card_pos.mp (by rw [ok.pending_holes card]; omega)
    have bound : ∀ z ∈ choices M, c z ≤ b := by
      intro z hz
      obtain ⟨hi,hp⟩ := mem_product.mp hz
      have step := takeShort_exec ok (mem_pending.mp hi) hp
      have h := ih z hz (step.valid ok)
      rw [takeShort, draw_holes ok (mem_pending.mp hi) (choosePair_mem hp x _),
          Nat.cast_sub (by omega), Nat.cast_one] at h
      exact h
    have havg : (∑ z ∈ choices M, c z) / (choices M).card ≤ b := by
      rw [div_le_iff₀ (show (0:ℝ) < (choices M).card from denom_pos two ne)]
      simpa only [nsmul_eq_mul, mul_comm b] using sum_le_card_nsmul _ _ _ bound
    rw [sum_add_distrib, add_div]
    exact (add_le_add (pending_step ok card multi two hr cube) havg).trans
      (le_of_eq (by unfold b; ring))

/-- The expected old-arc cost is at most 8 n^(4/3) f^(1/3). -/
theorem ShortPlan.expected (plan : ShortPlan x M c) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G)
    (multi : ∀ a, (univ.filter fun i => x i = a).card ≤ f) :
    c ≤ 8 * (Fintype.card G : ℝ) ^ (4/3 : ℝ) * (f : ℝ) ^ (1/3 : ℝ) := by
  have hn : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i,_⟩ := card_pos.mp
    (show 0 < (univ : Finset I).card from by rw [card_univ,card]; exact Fintype.card_pos)
  have hf : 0 < f := by
    apply lt_of_lt_of_le _ (multi (x i))
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩
  let r := ((Fintype.card G : ℝ) * f) ^ (1/3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have cube : r^3 = (Fintype.card G : ℝ) * f := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity), show (1/3 : ℝ) * ↑(3:ℕ) = 1 by norm_num,
      Real.rpow_one]
  refine (plan.bound ok card multi hr cube).trans ((allowance_le hn.le hr).trans_eq ?_)
  rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num,Real.rpow_add hn,Real.rpow_one]
  unfold r
  rw [Real.mul_rpow hn.le (Nat.cast_nonneg _)]
  ring

/-- A terminal branch with the exact sum of the lengths actually reversed. -/
inductive ShortEnd (x : I → G) : Matching I G → Matching I G → ℕ → Prop
  | leaf {M : Matching I G} (one : M.pending.card = 1) : ShortEnd x M M 0
  | node {M N : Matching I G} {i : I} {p : G × G} {k : ℕ} (hi : i ∈ M.pending)
      (hp : p ∈ M.holes.offDiag) (next : ShortEnd x (takeShort M x i p) N k) :
      ShortEnd x M N (short M x (x i) p + k)

theorem ShortEnd.exec {N : Matching I G} {k : ℕ} (run : ShortEnd x M N k)
    (ok : M.Valid x) : Exec x M N k ∧ N.pending.card = 1 := by
  induction run with
  | leaf one => exact ⟨.nil _,one⟩
  | node hi hp _ ih =>
    have step := takeShort_exec ok (mem_pending.mp hi) hp
    obtain ⟨tail,last⟩ := ih (step.valid ok)
    exact ⟨step.trans tail,last⟩

/-- Every realization of the ordered draws gives a genuine witness at a leaf. -/
theorem ShortEnd.finish {N : Matching I G} {k : ℕ} (run : ShortEnd x M N k)
    (ok : M.Valid x) (card : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    ∃ p q : I ≃ G, (∀ j, q j - p j = x j) ∧
      (∀ j ∈ N.used, p j = N.src j ∧ q j = N.dest x j) := by
  obtain ⟨e,one⟩ := run.exec ok
  obtain ⟨_,h⟩ := card_eq_one.mp one
  exact (e.valid ok).finish card h zero

end ModularGame.Lower
