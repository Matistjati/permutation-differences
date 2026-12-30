import ModularGame.ManyBatch

/-!
# Nonzero differences under adaptive sampling

Adding one value creates at most two new pairs at a fixed nonzero
difference. Only values in the two translates of the previous set can
do this. An exponential moment thus uses only a conditional point cap.
-/
open Finset
noncomputable section
namespace ModularGame.Many.Spread
open Mixing

variable {G J : Type*} [AddCommGroup G] [DecidableEq G]
  {Y : Finset G} {E : Finset J} {g : J → G} {z : G} {p D C : ℕ}

def danger (Y : Finset G) (z : G) :=
  Y.image (fun a => a+z) ∪ Y.image (fun a => a-z)

theorem danger_size (Y : Finset G) (z : G) : (danger Y z).card ≤ 2*Y.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem change (nz : z ≠ 0) (Y : Finset G) (a : G) :
    overlap (insert a Y) z ≤ overlap Y z + if a ∈ danger Y z then 2 else 0 := by
  let V := Y ∩ Y.image (fun v => v+z)
  let W := (insert a Y) ∩ (insert a Y).image (fun v => v+z)
  have old {v : G} (hv : v ∈ W) (out : v ∉ V) :
      a ∈ danger Y z ∧ v ∈ ({a,a+z} : Finset G) := by
    obtain ⟨mem,hit⟩ := mem_inter.mp hv
    obtain ⟨b,hb,eq⟩ := mem_image.mp hit
    change b+z = v at eq
    rcases mem_insert.mp mem with e | e
    · have kept : b ∈ Y := (mem_insert.mp hb).resolve_left (by
        intro same
        rw [same,e] at eq
        exact nz (add_left_cancel (eq.trans (add_zero _).symm)))
      exact ⟨mem_union_left _ (mem_image.mpr ⟨b,kept,eq.trans e⟩),by simp [e]⟩
    · have same := (mem_insert.mp hb).resolve_right fun h =>
        out (mem_inter.mpr ⟨e,mem_image.mpr ⟨b,h,eq⟩⟩)
      subst b
      exact ⟨mem_union_right _ (mem_image.mpr ⟨v,e,by rw [← eq,add_sub_cancel_right]⟩),
        by simp [← eq]⟩
  change W.card ≤ V.card + _
  split
  next =>
    have sub : W ⊆ V ∪ {a,a+z} := by
      intro v hv
      by_cases h : v ∈ V
      · exact mem_union_left _ h
      · exact mem_union_right _ (old hv h).2
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_le_two) _))
  next miss =>
    exact card_le_card fun _ hv => by_contra (fun he => miss (old hv he).1)

def moment (Y : Finset G) (z : G) := Real.exp ((overlap Y z:ℝ)/2)

theorem rise (nz : z ≠ 0) (Y : Finset G) (a : G) :
    moment (insert a Y) z ≤ moment Y z +
      (if a ∈ danger Y z then 2 else 0) * moment Y z := by
  have h := change nz Y a
  unfold moment
  split
  next hit =>
    rw [ite_eq_left hit] at h
    have le : (overlap (insert a Y) z:ℝ)/2 ≤ (overlap Y z:ℝ)/2 + 1 := by
      have l : (overlap (insert a Y) z:ℝ) ≤ overlap Y z + 2 := by exact_mod_cast h
      linarith
    apply (Real.exp_le_exp.mpr le).trans
    rw [Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (Real.exp_pos ((overlap Y z:ℝ)/2)).le]
  next miss =>
    rw [ite_eq_right miss,add_zero] at h
    rw [zero_mul,add_zero]
    exact Real.exp_le_exp.mpr (by gcongr)

theorem mass (limit : ∀ v, D*freq E g v ≤ C*E.card) (small : Y.card ≤ p) (z : G) :
    D*(Prune.hits E g (danger Y z)).card ≤ 2*p*(C*E.card) := by
  rw [Prune.hits_count,mul_sum]
  have h := sum_le_card_nsmul (danger Y z) (fun v => D*freq E g v)
    _ (fun v _ => limit v)
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ ((danger_size Y z).trans (Nat.mul_le_mul_left _ small)))

def drift (C p D : ℕ) := 4*(C:ℝ)*p/D

theorem single (limit : ∀ v, D*freq E g v ≤ C*E.card) (small : Y.card ≤ p)
    (dp : 0 < D) (nz : z ≠ 0) :
    ∑ j ∈ E, moment (insert (g j) Y) z ≤ E.card * (Real.exp (drift C p D)*moment Y z) := by
  have h := sum_le_sum (s:=E) (fun j _ => rise nz Y (g j))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← sum_filter,sum_const,nsmul_eq_mul] at h
  apply h.trans
  have le : ((Prune.hits E g (danger Y z)).card:ℝ)*2 ≤ E.card * drift C p D := by
    unfold drift
    have l : (D:ℝ)*(Prune.hits E g (danger Y z)).card ≤ 2*p*((C:ℝ)*E.card) := by
      exact_mod_cast mass limit small z
    field_simp
    linarith
  have weight : (E.card:ℝ) + (Prune.hits E g (danger Y z)).card * 2 ≤
      E.card * Real.exp (drift C p D) := by
    linarith only [le,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (drift C p D))
      (Nat.cast_nonneg (α:=ℝ) E.card)]
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right weight (Real.exp_pos _).le

end ModularGame.Many.Spread
