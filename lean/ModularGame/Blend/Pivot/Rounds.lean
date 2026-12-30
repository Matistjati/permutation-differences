import ModularGame.Blend.Pivot.Dyadic

/-!
# Bit sizes through every refinement of a merge

At a level with k splits still to do the block size is 2^k.
The number of permitted fractional blocks is the row dimension.
Splitting doubles the number of active columns at most. The trace
records the actual pivot sequence on the active columns only.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot
variable {G K : Type*} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
  {π : Equiv.Perm G} {w k t : ℕ} {Q R : ℤ}

inductive Levels (L : Line π) (F : G → K → ℚ) (w : ℕ) :
    ℕ → ℕ → (G → ℚ) → (G → ℚ) → Prop
  | leaf {t : ℕ} {u : G → ℚ} : Levels L F w t 0 u u
  | step {k t : ℕ} {u v z : G → ℚ} {R : ℤ}
      (small : (L.active (2^k) u).card ≤ 2*Fintype.card K)
      (doStep : Change L F (2^k) u v)
      (fit : Fits (Fintype.card K) w (t+1) R) (common : ∀ i, Over R (v i))
      (rest : Levels L F w (t+1) k v z) : Levels L F w t (k+1) u z

theorem rounds (L : Line π) (F : G → K → ℚ) (k : ℕ) (u : G → ℚ)
    (box : ∀ i, InBox (u i)) (flat : L.Flat (2^k) u)
    (few : (L.active (2^k) u).card ≤ Fintype.card K)
    (raw : ∀ i, Integer 1 (F i)) (pos : 0 < Fintype.card G)
    (dim : Fintype.card K ≤ 2*Fintype.card G) (word : 2*Fintype.card G ≤ 2^w)
    (old : Fits (Fintype.card K) w t Q) (baseDen : ∀ i, Over Q (u i)) :
    ∃ z R, Levels L F w t k u z ∧ Fits (Fintype.card K) w (t+k) R ∧
      (∀ i, Over R (z i)) ∧ L.Rounded F k u z ∧ (∀ i, InBox (z i)) ∧
      (∑ i, z i • F i) = ∑ i, u i • F i ∧
      (partials z).card ≤ Fintype.card K ∧
      (cut π (ones z)).card ≤ (cut π (ones u)).card + 4*Fintype.card K*k := by
  induction k generalizing u t Q with
  | zero =>
    rw [pow_zero,Line.active_last] at few
    exact ⟨u,Q,.leaf,old,baseDen,.leaf _,box,rfl,few,by simp⟩
  | succ k ih =>
    rw [pow_succ'] at flat few
    have small := (L.active_half (2^k) u).trans (Nat.mul_le_mul_left _ few)
    obtain ⟨v,R,step,fit,common,bound,next,keep,same,last⟩ :=
      level flat.half box F raw pos dim word old baseDen
    obtain ⟨z,D,trace,price,rates,rest,limits,he,finish,cross⟩ :=
      ih v bound next last fit common
    have h := Line.cut_step (by positivity) flat.half next keep
    rw [show t+1+k = t+(k+1) by omega] at price
    refine ⟨z,D,.step small step fit common trace,price,rates,
      .step small bound next keep same last rest,limits,he.trans same,finish,?_⟩
    rw [Nat.mul_succ]
    omega

/-- The basis construction gives the same rounding guarantee as
abstract rational elimination, with a bound on the common denominator
and on every final numerator. -/
theorem balanced (π : Equiv.Perm G) (F : G → K → ℚ) (d : 0 < Fintype.card K)
    (a : ℚ) (box : InBox a) (raw : ∀ i, Integer 1 (F i))
    (dim : Fintype.card K ≤ 2*Fintype.card G)
    (init : Over Q a) (nz : Q ≠ 0) (den : Q.natAbs ≤ 2^w)
    (wide : depth (Fintype.card G) + 1 ≤ w) :
    let k := depth (Fintype.card G)
    ∃ (L : Line π) (z : G → ℚ) (R : ℤ),
      Levels L F w 0 k (fun _ => a) z ∧ R ≠ 0 ∧
      R.natAbs ≤ 2^((2*Fintype.card K+1)*w^2) ∧
      (∀ i, ∃ p : ℤ, (R:ℚ)*z i = (p:ℚ) ∧ p.natAbs ≤ R.natAbs) ∧
      L.Rounded F k (fun _ => a) z ∧ (∀ i, InBox (z i)) ∧
      (∑ i, z i • F i) = a • ∑ i, F i ∧
      (partials z).card ≤ Fintype.card K ∧
      (cut π (ones z)).card ≤ 4*Fintype.card K*k := by
  intro k
  obtain ⟨L⟩ := line_exists π
  have pos : 0 < Fintype.card G := by omega
  have below : Fintype.card G < 2^k :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have word : 2*Fintype.card G ≤ 2^w := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) wide)
    change 2*Fintype.card G ≤ 2^(k+1)
    rw [pow_succ']
    omega
  have part (i : G) : L.part (2^k) i = 0 := Nat.div_eq_of_lt ((L.bounded i).trans below)
  have small : (L.active (2^k) (fun _ => a)).card ≤ Fintype.card K := by
    have sub : L.active (2^k) (fun _ => a) ⊆ {0} := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_singleton.mpr (part i)
    exact (card_le_card sub).trans (by simpa using (show 1 ≤ Fintype.card K from d))
  obtain ⟨z,R,trace,size,rates,run,bounds,eq,few,cost⟩ :=
    rounds L F k (fun _ => a) (fun _ => box) (fun _ _ _ => rfl) small raw pos
      dim word (show Fits (Fintype.card K) w 0 Q from ⟨nz,by simpa using den⟩) (fun _ => init)
  have base : cut π (ones (fun _ => a)) = ∅ := by
    by_cases h : a = 1 <;> simp [ones,cut,h]
  rw [base,card_empty,zero_add] at cost
  exact ⟨L,z,R,trace,size.1,size.finish (by change k+1 ≤ w at wide; omega),
    fun i => (rates i).bounded (by rw [abs_of_nonneg (bounds i).1]; exact (bounds i).2),
    run,bounds,eq.trans smul_sum.symm,few,cost⟩

end ModularGame.Blend.Pivot
