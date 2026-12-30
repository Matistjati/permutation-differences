import ModularGame.Kernels

/-!
# A fixed sequence of smoothing kernels

The sequence and all tests are chosen before the holes are randomized.
Afterwards the entire cut proof needs only the simultaneous peak tests.
-/
open Finset
noncomputable section
namespace ModularGame.Flow
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {D T H : Finset G} {ρ ν : G → ℝ} {a : G} {s t k l j Q : ℕ} {R L B C : ℝ}

abbrev Stage (G : Type*) := ℕ × (G → ℝ)

inductive Cascade (D T : Finset G) (l : ℕ) :
    ℕ → ℕ → (G → ℝ) → List (Stage G) → Prop
  | start (pos : 0 < D.card) :
      Cascade D T l 0 D.card (uniform D) [(D.card,uniform D)]
  | step {j k s t : ℕ} {ρ ν : G → ℝ} {stages : List (Stage G)}
      (prev : Cascade D T l j s ρ stages)
      (kernel : Kernel t ν) (growth : t ≤ 2*s)
      (rad : k*D.card ≤ l*t) (supp : ∀ v, ν v ≠ 0 → Ball T k v) :
      Cascade D T l (j+1) t (smooth ρ ν) ((t,smooth ρ ν) :: stages)

variable {stages : List (Stage G)}

theorem Cascade.last (c : Cascade D T l j s ρ stages) :
    Kernel s ρ ∧ (s,ρ) ∈ stages := by
  induction c with
  | start pos => exact ⟨uniform_kernel pos, by simp⟩
  | step _ ker _ _ _ ih => exact ⟨ih.1.conv ker, by simp⟩

theorem Cascade.size (c : Cascade D T l j s ρ stages) : stages.length = j+1 := by
  induction c with
  | start => rfl
  | step _ _ _ _ _ ih => rw [List.length_cons,ih]

theorem Cascade.kernels (c : Cascade D T l j s ρ stages) :
    ∀ p ∈ stages, Kernel p.1 p.2 := by
  induction c with
  | start pos => simpa using uniform_kernel pos
  | step prev ker _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · exact prev.last.1.conv ker
    · exact ih p old

theorem Cascade.pos (c : Cascade D T l j s ρ stages) : 0 < D.card := by
  induction c with
  | start pos => exact pos
  | step _ _ _ _ _ ih => exact ih

theorem Cascade.chain (c : Cascade D T l j s ρ stages)
    (rp : 0 ≤ R) (lp : (l:ℝ) ≤ L)
    (all : ∀ p ∈ stages, Low H L p.1 p.2) :
    Chain T (4*R*L^2) (supply H (R*D.card) (uniform D)) (supply H (R*D.card) ρ) j := by
  have pos := (Nat.cast_nonneg l).trans lp
  induction c with
  | start => exact .start _
  | @step j k s t ρ ν stages prev ker growth rad supp ih =>
    obtain ⟨q,mem⟩ := prev.last
    have low : Low H L s ρ := all _ (List.mem_cons_of_mem _ mem)
    have chain := ih (fun p hp => all p (List.mem_cons_of_mem _ hp))
    have dp := prev.pos
    have sp : 0 < (s:ℝ) := by exact_mod_cast q.pos
    have cost : 2 * k * (R*D.card*L/s) ≤ 4*R*L^2 := by
      have radius : (k:ℝ)*D.card ≤ L*t :=
        le_trans (show (k:ℝ)*D.card ≤ (l:ℝ)*t by exact_mod_cast rad)
          (mul_le_mul_of_nonneg_right lp (Nat.cast_nonneg _))
      exact dyadic_cost sp (by exact_mod_cast dp : 0 < (D.card:ℝ)) pos (by positivity)
        (by exact_mod_cast growth : (t:ℝ) ≤ 2*s) radius
        (le_of_eq (div_mul_cancel₀ _ sp.ne')) le_rfl
    rw [← smooth_supply]
    exact .step chain (q.supply_nn H (by positivity)) (low_peak low q.pos (by positivity))
      ker.nn ker.mass supp cost

theorem Cascade.cut (c : Cascade D T l j Q ρ stages)
    (rp : 0 ≤ R) (ratio : R*D.card ≤ 2*(Q:ℝ)) (lp : (l:ℝ) ≤ L)
    (levels : (j:ℝ) ≤ L) (sink : 2*L ≤ B) (gate : B + 4*R*(2*L)^3 ≤ C)
    (all : ∀ p ∈ stages, Low H L p.1 p.2)
    (A U : Finset G) (σ : Equiv.Perm G) :
    H.card * (R*D.card) ≤ cutCost (supply H (R*D.card) (uniform D))
      (H.card * (R*D.card)) B C A U T σ := by
  have pos := (Nat.cast_nonneg l).trans lp
  have up : L ≤ 2*L := by linarith
  have run := c.chain rp (lp.trans up) (H:=H) (fun p hp x => (all p hp x).trans up)
  obtain ⟨q,mem⟩ := c.last
  have final (x : G) : supply H (R*D.card) ρ x ≤ 2*L := by
    apply (low_peak (all _ mem) q.pos (by positivity) x).trans
    rw [div_le_iff₀ (by exact_mod_cast q.pos : 0 < (Q:ℝ))]
    linarith [mul_le_mul_of_nonneg_right ratio pos]
  have first := uniform_kernel c.pos
  exact run.cutCost_ge (levels.trans up) rp final (first.supply_mass _ _)
    (first.supply_nn _ (by positivity)) sink gate A U σ

theorem construct_levels (dp : 0 < D.card) (lo : D.card ≤ Q)
    (moves : ∀ t, D.card ≤ t → t ≤ Q →
      ∃ k, t ≤ (ball T k).card ∧ k*D.card ≤ l*t) (j : ℕ) :
    ∃ (ρ : G → ℝ) (stages : List (Stage G)),
      Cascade D T l j (min (2^j * D.card) Q) ρ stages ∧
        ∀ p ∈ stages, p.1 ≤ Q := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul,min_eq_left lo]
    exact ⟨_,_,.start dp,by simpa using lo⟩
  | succ j ih =>
    obtain ⟨ρ,stages,prev,small⟩ := ih
    let s := 2^j * D.card
    let t := min (2^(j+1) * D.card) Q
    have d : D.card ≤ s := Nat.le_mul_of_pos_left _ (by positivity)
    have eq : t = min (2*s) Q := by unfold t s; rw [pow_succ',mul_assoc]
    have low : D.card ≤ t := by rw [eq]; omega
    have high : t ≤ Q := min_le_right _ _
    have growth : t ≤ 2 * min (2^j * D.card) Q := by
      change t ≤ 2*min s Q
      rw [eq]
      omega
    obtain ⟨k,card,rad⟩ := moves t low high
    obtain ⟨ν,ker,supp⟩ := supported (dp.trans_le low) card
    refine ⟨_,_,.step prev ker growth rad supp,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · exact high
    · exact small p old

/-- All tests in this construction are chosen independently of H. -/
theorem cascade_exists (ha : a ∈ D) (big : Fintype.card G < 2^j)
    (lo : D.card ≤ Q) (hi : Q ≤ (reach D).card) :
    ∃ T ⊆ D, a ∈ T ∧ T.card ≤ 4*j+1 ∧
      ∃ (ρ : G → ℝ) (stages : List (Stage G)),
        Cascade D T (3*(4*j+1)) j Q ρ stages ∧ ∀ p ∈ stages, p.1 ≤ Q := by
  obtain ⟨T,sub,mem,sz,_,moves⟩ := small_moves ha big
  have dp := card_pos.mpr ⟨a,ha⟩
  have done : Q ≤ 2^j * D.card := hi.trans ((card_le_univ _).trans
    (big.le.trans (Nat.le_mul_of_pos_right _ dp)))
  have run := construct_levels dp lo (fun t tl th => moves t tl (th.trans hi)) j
  rw [min_eq_right done] at run
  exact ⟨T,sub,mem,sz,run⟩

end ModularGame.Flow
