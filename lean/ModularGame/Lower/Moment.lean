import ModularGame.Random
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Two orientations of the next insertion

We use the exact finite mean over a product of an arbitrary set of choices and
ordered hole pairs. The product of the two lengths dominates the square of
their minimum. This gives a slightly stronger constant than integrating a
tail bound.
-/

open Finset
open ModularGame.Matching
noncomputable section
namespace ModularGame.Lower

variable {I G J : Type*} [AddCommGroup G]
  {M : Matching I G} {x : I → G} {p : G × G} {a : G}

/-- First orientation of the reflected path associated to a value and pair. -/
def first (M : Matching I G) (x : I → G) (a : G) (p : G × G) : ℕ :=
  (M.path x (a + p.1 + p.2) p.1).card

/-- The cheaper orientation. -/
def short (M : Matching I G) (x : I → G) (a : G) (p : G × G) : ℕ :=
  min (first M x a p) (first M x a p.swap)

theorem short_eq :
    short M x a p =
      min (M.path x (a + p.1 + p.2) p.1).card (M.path x (a + p.1 + p.2) p.2).card := by
  simp only [short, first, Prod.fst_swap, Prod.snd_swap, add_right_comm a p.2 p.1]

variable [Fintype G] [DecidableEq G]

theorem twice_short_le (ok : M.Valid x) (hp : p ∈ M.holes.offDiag) (a : G) :
    2 * short M x a p ≤ M.used.card := by
  classical
  obtain ⟨hs,ht,hne⟩ := mem_offDiag.mp hp
  have dis := path_disjoint (h := a + p.1 + p.2) ok (mem_holes.mp hs) (mem_holes.mp ht) hne
  have sub : M.path x (a + p.1 + p.2) p.1 ∪ M.path x (a + p.1 + p.2) p.2 ⊆ M.used :=
    union_subset path_subset path_subset
  have h := card_le_card sub
  rw [card_union_of_disjoint dis] at h
  rw [short_eq]
  omega

theorem short_sum_le (ok : M.Valid x) (a : G) :
    ∑ p ∈ M.holes.offDiag, short M x a p ≤ Fintype.card G * M.used.card := by
  let f (p : G × G) := (a + p.1 + p.2, p.1)
  have inj : Set.InjOn f ↑M.holes.offDiag := by
    rintro ⟨s,t⟩ _ ⟨s',t'⟩ _ e
    simp [f] at e
    obtain ⟨e, rfl⟩ := e
    rw [add_left_cancel e]
  have sub : M.holes.offDiag.image f ⊆ (univ ×ˢ M.holes) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_univ _,(mem_offDiag.mp hp).1⟩
  let cost (q : G × G) := (M.path x q.1 q.2).card
  calc
    _ ≤ ∑ p ∈ M.holes.offDiag, cost (f p) := sum_le_sum fun _ _ => min_le_left _ _
    _ = ∑ q ∈ M.holes.offDiag.image f, cost q := (sum_image inj).symm
    _ ≤ ∑ q ∈ univ ×ˢ M.holes, cost q :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ h : G, ∑ s ∈ M.holes, (M.path x h s).card := sum_product _ _ _
    _ ≤ ∑ _h : G, M.used.card := sum_le_sum fun h _ =>
      sum_path_le ok h M.holes id (fun _ hs => mem_holes.mp hs) (Set.injOn_id _)
    _ = _ := by simp

theorem square_sum_le (ok : M.Valid x) :
    ∑ a : G, ∑ p ∈ M.holes.offDiag, short M x a p ^ 2 ≤
      Fintype.card G * M.used.card ^ 2 := by
  let f (z : G × G × G) := (z.1 + z.2.1 + z.2.2, z.2)
  let c (h s : G) := (M.path x h s).card
  let cost (z : G × G × G) := c z.1 z.2.1 * c z.1 z.2.2
  let P := (univ : Finset G) ×ˢ M.holes.offDiag
  have inj : Set.InjOn f ↑P := by
    rintro ⟨a,p⟩ _ ⟨b,q⟩ _ e
    obtain ⟨h,rfl⟩ := Prod.mk.inj e
    exact congrArg (fun z => (z,p)) (add_right_cancel (add_right_cancel h))
  have sub : P.image f ⊆ univ ×ˢ (M.holes ×ˢ M.holes) := by
    intro z hz
    obtain ⟨⟨a,p⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,ht,_⟩ := mem_offDiag.mp (mem_product.mp hp).2
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hs,ht⟩⟩
  have one (h : G) : ∑ p ∈ M.holes ×ˢ M.holes, c h p.1 * c h p.2 ≤ M.used.card ^ 2 := by
    rw [sum_product]
    simp only [← mul_sum, ← sum_mul, ← pow_two]
    exact Nat.pow_le_pow_left
      (sum_path_le ok h M.holes id (fun _ hs => mem_holes.mp hs) (Set.injOn_id _)) 2
  calc
    _ = ∑ z ∈ P, short M x z.1 z.2 ^ 2 := (sum_product _ _ _).symm
    _ ≤ ∑ z ∈ P, cost (f z) := by
      refine sum_le_sum fun z _ => ?_
      rw [short_eq, pow_two]
      exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    _ = ∑ z ∈ P.image f, cost z := (sum_image inj).symm
    _ ≤ ∑ z ∈ univ ×ˢ (M.holes ×ˢ M.holes), cost z :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ h : G, ∑ p ∈ M.holes ×ˢ M.holes, c h p.1 * c h p.2 := sum_product _ _ _
    _ ≤ ∑ _h : G, M.used.card ^ 2 := sum_le_sum fun h _ => one h
    _ = _ := by simp

variable {K : Finset J} {y : J → G} {f : ℕ}

theorem square_sum_weighted (ok : M.Valid x) (multi : ∀ a, (K.filter fun i => y i = a).card ≤ f) :
    ∑ z ∈ K ×ˢ M.holes.offDiag, short M x (y z.1) z.2 ^ 2 ≤
      f * (Fintype.card G * M.used.card ^ 2) := by
  let v (a : G) := ∑ p ∈ M.holes.offDiag, short M x a p ^ 2
  rw [sum_product]
  change ∑ i ∈ K, v (y i) ≤ _
  rw [← sum_fiberwise_of_maps_to' (g := y) (t := univ) (fun _ _ => mem_univ _) v]
  refine le_trans ?_ (Nat.mul_le_mul_left f (square_sum_le ok))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (multi a)

/-- The expected number of old arcs on the selected path. The choice set
may be the support of the remaining list or its entire set of indices. -/
def avgShort (M : Matching I G) (x : I → G) (K : Finset J) (y : J → G) : ℝ :=
  (∑ z ∈ K ×ˢ M.holes.offDiag, (short M x (y z.1) z.2 : ℝ)) /
    (K ×ˢ M.holes.offDiag).card

omit [AddCommGroup G] in
theorem denom (two : 1 < M.holes.card) (K : Finset J) :
    ((K ×ˢ M.holes.offDiag).card : ℝ) =
    (K.card : ℝ) * ((M.holes.card : ℝ) * (M.holes.card - (1:ℝ))) := by
  rw [card_product, pair_count, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]

omit [AddCommGroup G] in
theorem denom_pos (two : 1 < M.holes.card) (hK : K.Nonempty) :
    0 < ((K ×ˢ M.holes.offDiag).card : ℝ) := by
  rw [card_product, Nat.cast_mul]
  exact mul_pos (Nat.cast_pos.mpr (card_pos.mpr hK)) (pair_count_pos two)

theorem avgShort_square (ok : M.Valid x) (two : 1 < M.holes.card) (hK : K.Nonempty)
    (multi : ∀ a, (K.filter fun i => y i = a).card ≤ f) :
    avgShort M x K y ^ 2 ≤
    (f : ℝ) * (Fintype.card G * (M.used.card : ℝ)^2) / (K ×ˢ M.holes.offDiag).card := by
  let T := K ×ˢ M.holes.offDiag
  have pos := denom_pos two hK
  have est : (∑ z ∈ T, (short M x (y z.1) z.2 : ℝ)) ^ 2 ≤
      T.card * ((f : ℝ) * (Fintype.card G * (M.used.card : ℝ)^2)) := by
    have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => 1) (fun z => short M x (y z.1) z.2)
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at cs
    exact_mod_cast cs.trans (Nat.mul_le_mul_left T.card (square_sum_weighted ok multi))
  rw [avgShort, div_pow]
  apply (div_le_iff₀ (pow_pos pos 2)).mpr
  refine est.trans_eq ?_
  dsimp only [T]
  field_simp

theorem avgShort_sqrt (ok : M.Valid x) (two : 1 < M.holes.card) (hK : K.Nonempty)
    (multi : ∀ a, (K.filter fun i => y i = a).card ≤ f) :
    avgShort M x K y ≤ (M.used.card : ℝ) *
      Real.sqrt (((f : ℝ) * Fintype.card G) /
        ((K.card : ℝ) * ((M.holes.card : ℝ) * (M.holes.card - (1 : ℝ))))) := by
  have b := Real.le_sqrt_of_sq_le (avgShort_square ok two hK multi)
  rwa [denom two, ← mul_assoc, mul_comm _ ((M.used.card : ℝ)^2), mul_div_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at b

theorem avgShort_half (ok : M.Valid x) (two : 1 < M.holes.card) (hK : K.Nonempty) (y : J → G) :
    avgShort M x K y ≤ (M.used.card : ℝ) / 2 := by
  rw [avgShort, div_le_div_iff₀ (denom_pos two hK) (by norm_num), mul_comm, mul_comm (M.used.card : ℝ)]
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z hz => ?_
  exact_mod_cast twice_short_le ok (mem_product.mp hz).2 (y z.1)

theorem avgShort_count (ok : M.Valid x) (two : 1 < M.holes.card) (hK : K.Nonempty) (y : J → G) :
    avgShort M x K y ≤ (M.used.card : ℝ) *
      ((Fintype.card G : ℝ) / ((M.holes.card : ℝ) * (M.holes.card - (1:ℝ)))) := by
  have bound : ∑ z ∈ K ×ˢ M.holes.offDiag, (short M x (y z.1) z.2 : ℝ) ≤
      (K.card : ℝ) * (Fintype.card G * (M.used.card : ℝ)) := by
    rw [sum_product, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => ?_
    exact_mod_cast short_sum_le ok (y i)
  rw [avgShort, div_le_iff₀ (denom_pos two hK), denom two]
  refine bound.trans_eq ?_
  have h : 0 < (M.holes.card : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast two)
  have h' : (0:ℝ) < M.holes.card := by linarith
  field_simp

theorem avgShort_min (ok : M.Valid x) (two : 1 < M.holes.card) {X : Finset G}
    (hX : X.Nonempty) :
    avgShort M x X id ≤ (M.used.card : ℝ) *
      min (1/2) (min ((Fintype.card G : ℝ) / ((M.holes.card : ℝ) * (M.holes.card - (1:ℝ))))
      (Real.sqrt ((Fintype.card G : ℝ) /
        ((X.card : ℝ) * ((M.holes.card : ℝ) * (M.holes.card - (1:ℝ))))))) := by
  have multi : ∀ a, (X.filter fun i => id i = a).card ≤ 1 := by
    intro a
    refine card_le_one.mpr fun _ hi _ hj => ?_
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have h := avgShort_sqrt ok two hX multi
  rw [Nat.cast_one, one_mul] at h
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _), mul_min_of_nonneg _ _ (Nat.cast_nonneg _),
    ← mul_div_assoc, mul_one]
  exact le_min (avgShort_half ok two hX id) (le_min (avgShort_count ok two hX id) h)

/-- The minimum over distinct pending values and ordered pairs of holes. -/
def best (M : Matching I G) (x : I → G) (X : Finset G) : ℕ :=
  if h : (X ×ˢ M.holes.offDiag).Nonempty then
    (X ×ˢ M.holes.offDiag).inf' h (fun z => short M x z.1 z.2)
  else 0

theorem best_le {X : Finset G} (ha : a ∈ X) (hp : p ∈ M.holes.offDiag) :
    best M x X ≤ short M x a p := by
  have hz : (a,p) ∈ X ×ˢ M.holes.offDiag := mem_product.mpr ⟨ha,hp⟩
  rw [best, dite_eq_left ⟨_,hz⟩]
  exact Finset.inf'_le _ hz

theorem le_best {X : Finset G} (two : 1 < M.holes.card) (hX : X.Nonempty) {w : ℕ}
    (hw : ∀ a ∈ X, ∀ p ∈ M.holes.offDiag, w ≤ short M x a p) :
    w ≤ best M x X := by
  have pos := denom_pos two hX
  have h : (X ×ˢ M.holes.offDiag).Nonempty := card_pos.mp (Nat.cast_pos.mp pos)
  rw [best, dite_eq_left h]
  apply Finset.le_inf'
  intro z hz
  exact hw _ (mem_product.mp hz).1 _ (mem_product.mp hz).2

theorem best_mean {X : Finset G} (two : 1 < M.holes.card) (hX : X.Nonempty) :
    (best M x X : ℝ) ≤ avgShort M x X id := by
  rw [avgShort, le_div_iff₀ (denom_pos two hX), mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun z hz => Nat.cast_le.mpr <| best_le (mem_product.mp hz).1 (mem_product.mp hz).2

end ModularGame.Lower
