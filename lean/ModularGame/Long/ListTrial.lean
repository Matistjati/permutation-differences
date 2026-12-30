import ModularGame.Long.ListEnergy
import ModularGame.Long.Marginals

/-!
# The reflected experiment with continuations in a quotient

The expected energy and load estimates hold simultaneously with
a constant probability. We keep at least half the original packets.
-/
open Finset Matrix
open scoped Classical
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples Smooth

variable {α β G H : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
  [DecidableEq G] [Fintype G] [AddCommGroup G] [AddCommGroup H]
  {W U : Finset G} {j r Q : ℕ} {K A τ : ℝ} {σ : Equiv.Perm G}
  {x : α → G} {g : β → ℕ → G} {φ : G →+ H} {c : H}

def retained (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (h : G) (z : BatchDraws α β U Q j r) :=
  univ.filter (fun i => valid W σ x g (h-i.1.val) (z i))

def Ready (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (A K τ : ℝ) (h : G) (z : BatchDraws α β U Q j r) :=
  U.card*Q ≤ 2*(retained W σ x g h z).card ∧
  Low (uses U Q j σ x h) τ (packets z) ∧ Low (selected (Index U Q) β) τ (identities z) ∧
  energy (weights (sample U Q (touch σ x j) h) (packets z)) ≤
    8*visitBound U.card (Fintype.card G) (Fintype.card α) Q j A ∧
  energy (weights (sample U Q (allVisits W σ x g j r) h) z) ≤
    8*lateBound U.card (Fintype.card G) Q r A K ∧
  energy (weights (sample U Q (terminal W σ x g j r) h) z) ≤
    8*endBound U.card (Fintype.card G) Q r A K

omit [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype G] [DecidableEq G] in
theorem enough (h : G) (z : BatchDraws α β U Q j r)
    (low : discarded W σ x g h z ≤ U.card*(Q:ℝ)/2) :
    U.card*Q ≤ 2*(retained W σ x g h z).card := by
  let p := fun i : Index U Q => valid W σ x g (h-i.1.val) (z i)
  have size := card_filter_add_card_filter_not (s:=univ) p
  have eq : discarded W σ x g h z = ((univ.filter (fun i => ¬ p i)).card:ℝ) := by
    rw [← show (∑ _i ∈ univ.filter (fun i => ¬ p i), (1:ℝ)) =
      ((univ.filter (fun i => ¬ p i)).card:ℝ) by simp,sum_filter]
    unfold discarded
    exact sum_congr rfl fun i _ => by by_cases hi : p i <;> simp [flag,← show
      p i = valid W σ x g (h-i.1.val) (z i) from rfl,hi]
  rw [card_univ] at size
  simp only [Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at size
  rw [eq,le_div_iff₀ (by norm_num : (0:ℝ) < 2)] at low
  have le : (univ.filter (fun i => ¬ p i)).card *2 ≤ U.card*Q := by exact_mod_cast low
  have total : (univ.filter p).card + (univ.filter (fun i => ¬ p i)).card = U.card*Q := by
    convert! size using 1
  clear size
  change U.card*Q ≤ 2*(univ.filter p).card
  omega

structure Trial (m n a b Q j r m' : ℕ) (τ : ℝ) : Prop where
  many : 0 < m*Q
  error : rate j r m' n a ≤ 1/16
  first : (a+(n:ℝ))*Real.exp (2*intensity m a Q j-τ) ≤ 1/8
  lists : (b:ℝ)*Real.exp (2*((m:ℝ)*Q/b)-τ) ≤ 1/8

theorem and_fail (P Q : Prop) :
    flag (¬ (P ∧ Q)) ≤ flag (¬ P) + flag (¬ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [flag,p,q]

theorem mass_tail
    (b : Trial U.card (Fintype.card G) (Fintype.card α) (Fintype.card β) Q j r W.card τ)
    (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G) :
    avg (fun h => avg (fun z : BatchDraws α β U Q j r =>
      flag (¬ U.card*Q ≤ 2*(retained W σ x g h z).card))) ≤ 1/8 := by
  have pos : 0 < U.card*(Q:ℝ) := by exact_mod_cast b.many
  have drop := two_markov (fun h (z : BatchDraws α β U Q j r) => discarded W σ x g h z)
    (fun _ _ => sum_nonneg fun _ _ => flag_nn _) (show 0 < U.card*(Q:ℝ)/2 by positivity)
    (by linarith only [(loss_bound U W σ x g Q j r).trans (mul_le_mul_of_nonneg_left b.error pos.le)])
  apply le_trans _ drop
  apply mono
  intro h
  apply mono
  intro z
  by_cases low : discarded W σ x g h z ≤ U.card*(Q:ℝ)/2
  · rw [flag_not (not_not.mpr (enough h z low))]
    exact flag_nn _
  rw [flag_of (lt_of_not_ge low)]
  unfold flag
  split <;> norm_num

omit [Fintype G] [AddCommGroup G] in
theorem list_tail
    {n m' : ℕ} (b : Trial U.card n (Fintype.card α) (Fintype.card β) Q j r m' τ) :
    avg (fun z : BatchDraws α β U Q j r =>
      flag (¬ Low (selected (Index U Q) β) τ (identities z))) ≤ 1/8 := by
  rw [identities_avg α j r (fun z => flag (¬ Low (selected (Index U Q) β) τ z))]
  apply (identity_load _ _ _).trans
  simpa only [Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul] using b.lists

omit [AddCommGroup G] [DecidableEq G] [Nonempty α] in
theorem pair_tail {a b : ℝ} {P Q : G → α → Prop}
    (p : avg (fun h => avg (fun z => flag (¬ P h z))) ≤ a)
    (q : avg (fun h => avg (fun z => flag (¬ Q h z))) ≤ b) :
    avg (fun h => avg (fun z => flag (¬ (P h z ∧ Q h z)))) ≤ a+b := by
  have line := mono (fun h => mono (fun z => and_fail (P h z) (Q h z)))
  simp only [Samples.add] at line
  exact line.trans (add_le_add p q)

omit [AddCommGroup G] [DecidableEq G] [Nonempty α] in
theorem energy_tail {V : ℝ} (f : G → α → ℝ)
    (nn : ∀ h z, 0 ≤ f h z) (vp : 0 < V) (mean : avg (fun h => avg (f h)) ≤ V) :
    avg (fun h => avg (fun z => flag (¬ f h z ≤ 8*V))) ≤ 1/8 := by
  simp only [not_le]
  exact two_markov f nn (by positivity) (by linarith only [mean])

theorem quotient_continuations
    (a : Cosets W σ x g r φ c)
    (b : Trial U.card (Fintype.card G) (Fintype.card α) (Fintype.card β) Q j r W.card τ)
    (inj : Function.Injective x) (base : ∀ t, quad ((short (law x) σ j).row t) ≤ K)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ A) (ap : 0 ≤ A) :
    avg (fun h => avg (fun z : BatchDraws α β U Q j r =>
      flag (¬ Ready W σ x g A K τ h z))) ≤ 3/4 := by
  have up := Nat.pos_of_mul_pos_right b.many
  have qp := Nat.pos_of_mul_pos_left b.many
  have kp := (quad_nn _).trans (base 0)
  rw [show (3:ℝ)/4 = 1/8+(1/8+(1/8+(1/8+(1/8+1/8)))) by norm_num]
  unfold Ready
  refine pair_tail (mass_tail b σ x g) (pair_tail ?_ (pair_tail ?_ (pair_tail ?_
    (pair_tail ?_ ?_))))
  · have eq (h : G) := packets_avg β r (fun z => flag (¬ Low (uses U Q j σ x h) τ z))
    simp only [eq]
    exact (simultaneous U Q j σ x τ).trans b.first
  · rw [constant]
    exact list_tail b
  · refine energy_tail (fun h z => energy (weights (sample U Q (touch σ x j) h) (packets z)))
      (fun _ _ => energy_nn _) (by unfold visitBound; positivity) ?_
    have eq (h : G) := packets_avg β r (fun z => energy (weights (sample U Q (touch σ x j) h) z))
    simp only [eq]
    exact first_visits inj σ flat ap Q j
  · exact energy_tail (fun h z => energy (weights (sample U Q (allVisits W σ x g j r) h) z))
      (fun _ _ => energy_nn _) (by unfold lateBound; positivity) (a.late_energy base flat ap Q)
  exact energy_tail (fun h z => energy (weights (sample U Q (terminal W σ x g j r) h) z))
    (fun _ _ => energy_nn _) (by unfold endBound; positivity) (a.terminal_energy base flat ap Q)

end ModularGame.Long.ListWalk
