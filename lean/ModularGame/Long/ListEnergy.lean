import ModularGame.Long.ListMix

/-!
# Both quadratic bounds for continuations in a quotient
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples Smooth

variable {G H α β : Type*} [AddCommGroup G] [AddCommGroup H]
  {σ : Equiv.Perm G} {x : α → G} {g : β → ℕ → G}
  {W U : Finset G} {φ : G →+ H} {c : H} {j r : ℕ}

theorem Cosets.visit_high (a : Cosets W σ x g r φ c)
    (u : G) (z : Draw α β j r) (w : G) : allVisits W σ x g j r u z w ≤ 1 := by
  let f (i : Fin (r+1)) := record W σ x j r u (g z.1) i z.2.2 w
  change ∑ i, f i ≤ 1
  by_cases some : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := some
    rw [sum_eq_single i]
    · unfold f record flag
      split <;> norm_num
    · exact fun k _ ne => of_not_not fun hk => ne (a.distinct u z.1 w hk hi)
    simp
  push Not at some
  simp [some]

variable [Fintype G]

theorem record_mass (W : Finset G) (σ : Equiv.Perm G) (x : α → G)
    (t : G) (l : ℕ → G) (i : Fin (r+1)) (e : Packet α j) :
    ∑ w, record W σ x j r t l i e w ≤ 1 := by
  classical
  by_cases live : Live W σ x t e l r <;> simp [record,flag,live]

theorem record_col (W : Finset G) (σ : Equiv.Perm G) (x : α → G)
    (l : ℕ → G) (i : Fin (r+1)) (e : Packet α j) (w : G) :
    ∑ t, record W σ x j r t l i e w ≤ 1 := by
  classical
  let eq := (Equiv.ofBijective _ (bijective σ x j e)).trans (path σ l i.val)
  have bound (t : G) : record W σ x j r t l i e w ≤ flag (eq t = w) := by
    change flag (_ ∧ eq t = w) ≤ _
    unfold flag
    split_ifs <;> norm_num; tauto
  exact (sum_le_sum (fun t _ => bound t)).trans_eq
    ((eq.sum_comp (fun y => flag (y=w))).trans (by simp [flag]))

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

theorem terminal_col (W : Finset G) (σ : Equiv.Perm G) (x : α → G)
    (g : β → ℕ → G) (j r : ℕ) (w : G) :
    ∑ t, matrix (terminal W σ x g j r) t w ≤ 1 := by
  change ∑ t, avg (fun z => terminal W σ x g j r t z w) ≤ 1
  rw [← Samples.total (fun z t => terminal W σ x g j r t z w)]
  exact (mono (fun z : Draw α β j r => record_col W σ x (g z.1) z.2.1 z.2.2 w)).trans_eq
    (constant _)

theorem visits_col (W : Finset G) (σ : Equiv.Perm G) (x : α → G)
    (g : β → ℕ → G) (j r : ℕ) (w : G) :
    ∑ t, matrix (allVisits W σ x g j r) t w ≤ (r:ℝ)+1 := by
  simp only [allVisits_matrix,← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (terminal_col _ _ _ _ _ _ _)

variable [DecidableEq G] {K A : ℝ}

def endBound (m n Q r : ℕ) (A K : ℝ) :=
  Q^2 * ((m:ℝ)^2/n + A*(K/(r+1:ℝ))) + m*(Q:ℝ)

def lateBound (m n Q r : ℕ) (A K : ℝ) :=
  Q^2 * ((m:ℝ)^2/n * (r+1:ℝ)^2 + A*((r+1:ℝ)*K)) + m*Q*(r+1:ℝ)

theorem Cosets.terminal_energy (a : Cosets W σ x g r φ c)
    (base : ∀ t, quad ((short (law x) σ j).row t) ≤ K)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ A) (ap : 0 ≤ A) (Q : ℕ) :
    avg (fun h => avg (fun z => energy (weights (sample U Q (terminal W σ x g j r) h) z))) ≤
      endBound U.card (Fintype.card G) Q r A K := by
  have high (t : G) (z : Draw α β j r) (w : G) : terminal W σ x g j r t z w ≤ 1 := by
    unfold terminal record flag
    split <;> norm_num
  have h := reflected (terminal W σ x g j r) (fun _ _ _ => flag_nn _) high
    (fun t z => record_mass W σ x t (g z.1) z.2.1 z.2.2)
    (terminal_col W σ x g j r) (a.terminal_row base) flat ap Q
  simpa only [one_pow,mul_one,endBound] using h

theorem Cosets.late_energy (a : Cosets W σ x g r φ c)
    (base : ∀ t, quad ((short (law x) σ j).row t) ≤ K)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ A) (ap : 0 ≤ A) (Q : ℕ) :
    avg (fun h => avg (fun z => energy (weights (sample U Q (allVisits W σ x g j r) h) z))) ≤
      lateBound U.card (Fintype.card G) Q r A K := by
  have mass (t : G) (z : Draw α β j r) : ∑ w, allVisits W σ x g j r t z w ≤ (r:ℝ)+1 := by
    unfold allVisits
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) (fun i : Fin (r+1) => fun _ =>
      record_mass W σ x t (g z.1) i z.2.2)
  exact reflected (allVisits W σ x g j r) (fun _ _ _ => sum_nonneg (fun _ _ => flag_nn _))
    (a.visit_high (j:=j)) mass (visits_col _ _ _ _ _ _) (a.visit_row base) flat ap Q

end ModularGame.Long.ListWalk
