import ModularGame.Flips
import ModularGame.Support.Moment

/-!
# A joint experiment for random path reversals

A draw records the final matching, the successive path starts in chronological
order and the number of old arcs traversed. We retain all three coordinates
when integrating a test function.
-/
open Finset
noncomputable section
namespace ModularGame.MixingJoint
open Mixing Support Matching

structure Draw (I G : Type*) (j : ℕ) where
  result : Matching I G
  sample : Fin j → G
  work : ℕ

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {j : ℕ}

def Draw.prepend (r : Draw I G j) (v : G) (d : ℕ) : Draw I G (j+1) :=
  ⟨r.result,Fin.cons v r.sample,d + r.work⟩

/-- Each sample is the start of the actual path reversed at that step. -/
inductive History (x : I → G) : Matching I G → (j : ℕ) → Draw I G j → Prop
  | start (M : Matching I G) : History x M 0 ⟨M,Fin.elim0,0⟩
  | next {M : Matching I G} {p : G × G} {f : G → G} {j : ℕ} {r : Draw I G j}
      (hp : p ∈ events M) (pair : M.Pairing x p.1 f)
      (child : History x (swap M x p) j r) :
      History x M (j+1) (r.prepend (f p.2) (M.path x p.1 p.2).card)

theorem History.flips {r : Draw I G j} (h : History x M j r) :
    Few.Flips x M j r.result r.work := by
  induction h with
  | start => exact .nil _
  | next hp _ _ ih => exact .step hp ih

theorem History.valid {r : Draw I G j} (h : History x M j r) (ok : M.Valid x) :
    r.result.Valid x ∧ r.result.used = M.used ∧ r.result.holes.card = M.holes.card := by
  obtain ⟨hr,used⟩ := h.flips.valid ok
  exact ⟨hr,used,by rw [hr.card_holes,used,ok.card_holes]⟩

open scoped Classical in
def origin (x : I → G) (M : Matching I G) (h : G) : G → G :=
  if ok : M.Valid x then (pairing_exists ok h).choose else id

theorem origin_pair (ok : M.Valid x) (h : G) : M.Pairing x h (origin x M h) := by
  rw [origin,dite_eq_left ok]
  exact (pairing_exists ok h).choose_spec

def record (x : I → G) (M : Matching I G) (p : G × G) (r : Draw I G j) :=
  r.prepend (origin x M p.1 p.2) (M.path x p.1 p.2).card

/-- Use the same uniform reflection and terminal hole for all coordinates. -/
def joint (x : I → G) : (j : ℕ) → Matching I G → (Draw I G j → ℝ) → ℝ
  | 0, M, pay => pay ⟨M,Fin.elim0,0⟩
  | j+1, M, pay => (∑ p ∈ events M, joint x j (swap M x p)
      (fun r => pay (record x M p r))) / (events M).card

private theorem push {A B : Type*} {P : A → Prop} {Q : B → Prop}
    {μ : (A → ℝ) → ℝ} (law : Moment P 1 μ) (k : A → B) (ok : ∀ a, P a → Q (k a)) :
    Moment Q 1 (fun u => μ (fun a => u (k a))) := by
  refine ⟨law.constant,?_,fun u v => law.plus _ _,fun c u => law.scale _ _,?_⟩
  · intro u v cmp
    exact law.mono (fun a ha => cmp _ (ok a ha))
  intro u v lim
  exact law.tends (u:=fun t a => u t (k a)) (v:=fun a => v (k a))
    (fun a ha => lim _ (ok a ha))

theorem law (ok : M.Valid x) (pos : 0 < M.holes.card) (j : ℕ) :
    Moment (History x M j) 1 (joint x j M) := by
  induction j generalizing M with
  | zero => exact Moment.point (.start M)
  | succ j ih =>
    have child (p : G × G) (hp : p ∈ events M) :
        Moment (History x M (j+1)) 1
          (fun pay => joint x j (swap M x p) (fun r => pay (record x M p r))) :=
      push (ih (swap_valid ok hp) (by rwa [swap_size ok hp])) (record x M p)
        (fun _ hr => .next hp (origin_pair ok p.1) hr)
    have h := (Moment.sum (events M) (p:=fun _ => 1)
      (eval:=fun p pay => joint x j (swap M x p) (fun r => pay (record x M p r)))
      child).div (Nat.cast_nonneg (events M).card)
    rw [sum_const,nsmul_eq_mul,mul_one,div_self (event_pos pos).ne'] at h
    exact h

theorem matching (x : I → G) (M : Matching I G) (j : ℕ) (u : Matching I G → ℝ) :
    joint x j M (fun r => u r.result) = forecast x u j M := by
  induction j generalizing M with
  | zero => rfl
  | succ j ih =>
    rw [joint,forecast]
    exact congrArg (· / ((events M).card:ℝ)) (sum_congr rfl fun _ _ => ih _)

theorem work (ok : M.Valid x) (pos : 0 < M.holes.card) (j : ℕ) :
    joint x j M (fun r => (r.work:ℝ)) = cost x j M := by
  induction j generalizing M with
  | zero => simp [joint,cost]
  | succ j ih =>
    rw [joint,cost]
    apply congrArg (· / ((events M).card:ℝ))
    apply sum_congr rfl
    intro p hp
    have valid := swap_valid ok hp
    have positive : 0 < (swap M x p).holes.card := by rwa [swap_size ok hp]
    have h := law valid positive j
    simp only [record,Draw.prepend,Nat.cast_add]
    rw [h.plus,h.constant,one_mul,ih valid positive]

/-- The probability of each full tuple is exactly n⁻ʲ, including tuples
with repeated values. This equality holds against every test on the tuple. -/
theorem samples (ok : M.Valid x) (pos : 0 < M.holes.card) (j : ℕ)
    (u : (Fin j → G) → ℝ) :
    joint x j M (fun r => u r.sample) = (∑ s, u s) / (Fintype.card G:ℝ)^j := by
  induction j generalizing M with
  | zero =>
    rw [joint,Fintype.sum_unique,pow_zero,div_one]
    exact congrArg u (Subsingleton.elim _ _)
  | succ j ih =>
    let f (v : G) (s : Fin j → G) := u (Fin.cons v s)
    let g (v : G) := (∑ s, f v s) / (Fintype.card G:ℝ)^j
    have line (p : G × G) (hp : p ∈ events M) :
        joint x j (swap M x p) (fun r => u (record x M p r).sample) =
          g (origin x M p.1 p.2) :=
      ih (swap_valid ok hp) (by rwa [swap_size ok hp]) (f _)
    have decompose : ∑ s, u s = ∑ v, ∑ s, f v s := by
      rw [← (Fin.consEquiv (fun _ : Fin (j+1) => G)).sum_comp u,Fintype.sum_prod_type]
      rfl
    rw [joint,sum_congr rfl line,marginal ok (origin_pair ok) g,event_card,Nat.cast_mul,
      decompose,pow_succ]
    unfold g
    rw [← sum_div]
    have np : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

def Draw.seen (r : Draw I G j) : Finset G := univ.image r.sample

omit [AddCommGroup G] [Fintype G] in
theorem Draw.seen_prepend (r : Draw I G j) (v : G) (d : ℕ) :
    (r.prepend v d).seen = insert v r.seen := by
  ext a
  simp [seen,prepend,Fin.exists_fin_succ,eq_comm]

/-- Count final holes outside the accumulated sample set. Keeping the
accumulator arbitrary allows us to condition on the first step. -/
theorem unseen_bound (ok : M.Valid x) (pos : 0 < M.holes.card) (j : ℕ) (T : Finset G) :
    joint x j M (fun r => score (unseen (T ∪ r.seen)) r.result) ≤
      factor M.holes.card ^ j * score (unseen T) M := by
  induction j generalizing M T with
  | zero => simp [joint,Draw.seen]
  | succ j ih =>
    have line (p : G × G) (hp : p ∈ events M) :
        joint x j (swap M x p) (fun r =>
          score (unseen (T ∪ (record x M p r).seen)) (record x M p r).result) ≤
          factor M.holes.card ^ j * (score (unseen T) M - unseen T p.2) := by
      have size := swap_size ok hp
      have child := ih (swap_valid ok hp) (by rwa [size]) (insert (origin x M p.1 p.2) T)
      rw [size] at child
      simp only [record,Draw.seen_prepend,union_insert,← insert_union]
      apply child.trans
      exact mul_le_mul_of_nonneg_left (unseen_step ok (origin_pair ok p.1) hp T)
        (pow_nonneg (factor_nonneg pos) _)
    rw [joint,div_le_iff₀ (event_pos pos)]
    apply (sum_le_sum line).trans
    rw [← mul_sum,loss pos,pow_succ]
    exact le_of_eq (by ring)

def Draw.missed (r : Draw I G j) : ℝ := if r.result.holes ⊆ r.seen then 0 else 1

/-- The probability of a missed hole satisfies the coupon bound in the
joint experiment. No conditioning on the coverage event is needed. -/
theorem coverage (ok : M.Valid x) (pos : 0 < M.holes.card) (j : ℕ) :
    joint x j M Draw.missed ≤ factor M.holes.card ^ j * M.holes.card ∧
    factor M.holes.card ^ j * M.holes.card ≤ bias M.holes.card j := by
  have eq : score (unseen ∅) M = M.holes.card := by simp [score,unseen]
  constructor
  · have upper := unseen_bound ok pos j ∅
    rw [eq] at upper
    apply le_trans _ upper
    apply (law ok pos j).mono
    intro r _
    rw [empty_union,Draw.missed]
    have nn (v : G) (_ : v ∈ r.result.holes) : 0 ≤ unseen r.seen v := by
      unfold unseen
      split <;> norm_num
    split
    · exact sum_nonneg nn
    next bad =>
      obtain ⟨v,hv,miss⟩ := not_subset.mp bad
      exact le_trans (by simp [unseen,miss] : (1:ℝ) ≤ unseen r.seen v)
        (single_le_sum nn hv)
  · rw [← eq]
    exact bias_le pos (fun _ => by simp [unseen]) j

end ModularGame.MixingJoint
