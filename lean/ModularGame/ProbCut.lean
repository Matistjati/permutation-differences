import ModularGame.Cascade

/-!
# Probabilistic cut theorem for the actual random-hole process

One fixed small subset of moves suffices. The bad event quantifies
simultaneously over every cut and every extension permutation.
-/
open Finset
noncomputable section
namespace ModularGame.Flow
open Mixing
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {D T H : Finset G} {ρ : G → ℝ} {a : G} {l j Q : ℕ} {R L B C : ℝ}
  {stages : List (Stage G)} {x : I → G} {M : Matching I G}

open scoped Classical in
def failed (H D T : Finset G) (R B C : ℝ) : ℝ :=
  if ∃ (A U : Finset G) (σ : Equiv.Perm G),
      cutCost (supply H (R*D.card) (uniform D)) (H.card * (R*D.card)) B C A U T σ <
        H.card * (R*D.card) then 1 else 0

def flag (L : ℝ) (p : Stage G × G) (N : Matching I G) :=
  excess (test p.1.1 p.1.2 p.2) L N.holes

def errorRate (n m j Q : ℕ) (L : ℝ) :=
  bias m j + Real.exp (-L + j * (2 * ((Q:ℝ)/n)))

theorem flag_bound (ok : M.Valid x) (pos : 0 < M.holes.card) (p : Stage G × G)
    (ker : Kernel p.1.1 p.1.2) (le : p.1.1 ≤ Q) (steps : ℕ) (L : ℝ) :
    forecast x (flag L p) steps M ≤
      errorRate (Fintype.card G) M.holes.card steps Q L := by
  have nn (t : G) : 0 ≤ test p.1.1 p.1.2 p.2 t := mul_nonneg (Nat.cast_nonneg _) (ker.nn _)
  have bd (t : G) : test p.1.1 p.1.2 p.2 t ≤ 1 := ker.bound _
  apply (peak ok pos nn bd L steps).trans
  rw [ker.test_mean]
  unfold errorRate
  apply add_le_add le_rfl
  apply Real.exp_le_exp.mpr
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _)

open scoped Classical in
theorem Cascade.union (c : Cascade D T l j Q ρ stages)
    (rp : 0 ≤ R) (ratio : R*D.card ≤ 2*(Q:ℝ)) (lp : (l:ℝ) ≤ L)
    (levels : (j:ℝ) ≤ L) (sink : 2*L ≤ B) (gate : B + 4*R*(2*L)^3 ≤ C)
    (N : Matching I G) :
    failed N.holes D T R B C ≤
      ∑ p ∈ stages.toFinset ×ˢ (univ : Finset G), flag L p N := by
  have nn (p : Stage G × G) (_ : p ∈ stages.toFinset ×ˢ (univ : Finset G)) :
      0 ≤ flag L p N := by unfold flag excess; split <;> norm_num
  unfold failed
  split
  next bad =>
    obtain ⟨A,U,σ,bad⟩ := bad
    have no : ¬ ∀ p ∈ stages, Low N.holes L p.1 p.2 :=
      fun h => not_lt_of_ge (c.cut rp ratio lp levels sink gate h A U σ) bad
    unfold Low at no
    push Not at no
    obtain ⟨i,hi,t,large⟩ := no
    have mem : (i,t) ∈ stages.toFinset ×ˢ (univ : Finset G) :=
      mem_product.mpr ⟨List.mem_toFinset.mpr hi,mem_univ _⟩
    have e : flag L (i,t) N = 1 := by
      unfold flag excess
      rw [ite_eq_left large.le]
    exact (le_of_eq e.symm).trans (single_le_sum nn mem)
  next => exact sum_nonneg nn

theorem Cascade.tail (c : Cascade D T l j Q ρ stages)
    (small : ∀ p ∈ stages, p.1 ≤ Q)
    (rp : 0 ≤ R) (ratio : R*D.card ≤ 2*(Q:ℝ)) (lp : (l:ℝ) ≤ L)
    (levels : (j:ℝ) ≤ L) (sink : 2*L ≤ B) (gate : B + 4*R*(2*L)^3 ≤ C)
    (ok : M.Valid x) (pos : 0 < M.holes.card) (steps : ℕ) :
    forecast x (fun N => failed N.holes D T R B C) steps M ≤
      ((j:ℝ)+1) * Fintype.card G *
        errorRate (Fintype.card G) M.holes.card steps Q L := by
  classical
  let tests := stages.toFinset ×ˢ (univ : Finset G)
  have count : (tests.card:ℝ) ≤ ((j:ℝ)+1) * Fintype.card G := by
    have e := List.toFinset_card_le stages
    rw [c.size] at e
    unfold tests
    rw [card_product,card_univ]
    exact_mod_cast Nat.mul_le_mul_right (Fintype.card G) e
  have est (p : Stage G × G) (hp : p ∈ tests) : forecast x (flag L p) steps M ≤
      errorRate (Fintype.card G) M.holes.card steps Q L := by
    have mem := List.mem_toFinset.mp (mem_product.mp hp).1
    exact flag_bound ok pos p (c.kernels _ mem) (small _ mem) steps L
  apply (forecast_mono x (c.union rp ratio lp levels sink gate) M steps).trans
  rw [forecast_sum]
  apply (sum_le_card_nsmul _ _ _ est).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right count (by unfold errorRate bias; positivity)

/-- End-to-end cut probability. The subset is independent of the
starting matching, the input labels, the random choices and the
permutation used to complete the current partial realization. -/
theorem random_cut (ha : a ∈ D) (big : Fintype.card G < 2^j)
    (lo : D.card ≤ Q) (hi : Q ≤ (reach D).card)
    (rp : 0 ≤ R) (ratio : R*D.card ≤ 2*(Q:ℝ))
    (lp : (3*(4*j+1):ℕ) ≤ L) (sink : 2*L ≤ B) (gate : B + 4*R*(2*L)^3 ≤ C) :
    ∃ T ⊆ D, a ∈ T ∧ T.card ≤ 4*j+1 ∧
      ∀ (x : I → G) (M : Matching I G), M.Valid x → 0 < M.holes.card → ∀ steps,
        forecast x (fun N => failed N.holes D T R B C) steps M ≤
          ((j:ℝ)+1) * Fintype.card G *
            errorRate (Fintype.card G) M.holes.card steps Q L := by
  obtain ⟨T,sub,mem,sz,ρ,stages,c,small⟩ := cascade_exists ha big lo hi
  have levels : (j:ℝ) ≤ L := (Nat.cast_le.mpr (by omega : j ≤ 3*(4*j+1))).trans lp
  exact ⟨T,sub,mem,sz,fun _ _ ok pos steps =>
    c.tail small rp ratio lp levels sink gate ok pos steps⟩

end ModularGame.Flow
